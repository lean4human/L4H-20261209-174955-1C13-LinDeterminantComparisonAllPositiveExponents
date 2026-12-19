import Target

open Matrix ComplexOrder MatrixOrder

noncomputable def linDet_absPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (p : ℝ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => (Real.sqrt x) ^ p) (Xᴴ * X)

private lemma linDet_cfc_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M U : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (f : ℝ → ℝ) :
    cfc f (U * M * Uᴴ) = U * cfc f M * Uᴴ := by
  let u : Matrix.unitaryGroup ι ℂ := ⟨U, hU1, hU2⟩
  let φ : Matrix ι ι ℂ →⋆ₐ[ℝ] Matrix ι ι ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u).toStarAlgHom.restrictScalars ℝ
  have hφ : ∀ X, φ X = U * X * Uᴴ := fun _ => rfl
  have hcont : Continuous φ := by
    change Continuous (fun X : Matrix ι ι ℂ => U * X * Uᴴ)
    fun_prop
  have hUM : (U * M * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
  have hcontf : ContinuousOn f (spectrum ℝ M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_discreteTopology
  have h := StarAlgHom.map_cfc φ f M hcontf hcont hM.isSelfAdjoint hUM.isSelfAdjoint
  simpa [hφ] using h.symm

private lemma linDet_cfc_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i => (d i : ℂ))) =
      Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hD : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; ext i; simp
  have hd_mem : ∀ i : ι, d i ∈ spectrum ℝ D := by
    intro i
    rw [spectrum.mem_iff]
    intro hunit
    have hdet : IsUnit (algebraMap ℝ (Matrix ι ι ℂ) (d i) - D).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hdiag : algebraMap ℝ (Matrix ι ι ℂ) (d i) - D =
        Matrix.diagonal (fun j => ((d i - d j : ℝ) : ℂ)) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [D, Algebra.algebraMap_eq_smul_one]
      · simp [D, hab, Algebra.algebraMap_eq_smul_one]
    rw [hdiag, Matrix.det_diagonal] at hdet
    have hzero : ∏ j : ι, ((d i - d j : ℝ) : ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hzero] at hdet
    exact not_isUnit_zero hdet
  let φ : C(spectrum ℝ D, ℝ) →⋆ₐ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun g => Matrix.diagonal (fun i => (g ⟨d i, hd_mem i⟩ : ℂ))
      map_one' := by
        ext i j
        by_cases h : i = j <;> simp [h, Matrix.one_apply]
      map_mul' := fun g₁ g₂ => by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; simp
      map_zero' := by ext i j; simp
      map_add' := fun g₁ g₂ => by
        ext i j
        by_cases h : i = j <;> simp [h]
      commutes' := fun r => by
        ext i j
        by_cases h : i = j <;> simp [h, Algebra.algebraMap_eq_smul_one]
      map_star' := fun g => by
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
        congr 1; ext i; simp }
  have hφ_cont : Continuous φ := by
    apply continuous_matrix
    intro i j
    by_cases h : i = j
    · subst h
      have hev : Continuous (fun g : C(spectrum ℝ D, ℝ) => g ⟨d i, hd_mem i⟩) :=
        continuous_eval_const (⟨d i, hd_mem i⟩ : spectrum ℝ D)
      have hcomp : Continuous (fun g : C(spectrum ℝ D, ℝ) => ((g ⟨d i, hd_mem i⟩ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp hev
      simpa [φ, Matrix.diagonal_apply_eq] using hcomp
    · simpa [φ, Matrix.diagonal_apply_ne _ h] using continuous_const
  have hφ_id : φ (.restrict (spectrum ℝ D) (.id ℝ)) = D := by
    ext i j
    by_cases h : i = j <;> simp [φ, D, h]
  have heq := cfcHom_eq_of_continuous_of_map_id hD.isSelfAdjoint φ hφ_cont hφ_id
  have hcontf : ContinuousOn f (spectrum ℝ D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_discreteTopology
  rw [cfc_apply f D hD.isSelfAdjoint hcontf, heq]
  rfl

private lemma linDet_absPow_eq_target {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) {p : ℝ} (hp : 0 < p) :
    LinDeterminantComparison.absPow X p = linDet_absPow X p := by
  unfold LinDeterminantComparison.absPow linDet_absPow
  have hH : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have hsqrt : CFC.sqrt (Xᴴ * X) = cfc Real.sqrt (Xᴴ * X) := by
    rw [CFC.sqrt_eq_cfc]
    have hnonneg : ∀ x ∈ spectrum ℝ (Xᴴ * X), 0 ≤ x := by
      intro x hx
      rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      exact hH.eigenvalues_nonneg i
    rw [cfc_nnreal_eq_real (fun x : NNReal => NNReal.sqrt x) (Xᴴ * X)]
    refine cfc_congr fun x hx => ?_
    have hx0 : 0 ≤ x := hnonneg x hx
    simp [Real.toNNReal_of_nonneg hx0]
  rw [hsqrt]
  rw [← cfc_comp (g := fun x : ℝ => x ^ p) (f := Real.sqrt) (Xᴴ * X)
    (ha := hH.isHermitian.isSelfAdjoint)
    (hg := (Real.continuous_rpow_const (le_of_lt hp)).continuousOn)
    (hf := Real.continuous_sqrt.continuousOn)]
  rfl

-- Helper for Step 1: pure matrix trace comparison given spectral data
private lemma linDet_trace_ineq_from_sym {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℂ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) {p : ℝ} (hp : 0 < p)
    (hZsym : Z * Matrix.diagonal (fun i => (d i : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) * Zᴴ) :
    Complex.re (Matrix.trace (Zᴴ * Z * Matrix.diagonal (fun i => (((d i) ^ p : ℝ) : ℂ)))) ≤
      Complex.re (Matrix.trace (Z * Zᴴ * Matrix.diagonal (fun i => (((d i) ^ p : ℝ) : ℂ)))) := by
  have hZnorm : ∀ i j, ‖Z i j‖ ^ 2 * (d j) ^ 2 = (d i) ^ 2 * ‖Z j i‖ ^ 2 := by
    intro i j
    have hij := congr_arg (fun M : Matrix ι ι ℂ => M i j) hZsym
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply] at hij
    have hnorm := congr_arg (fun z : ℂ => ‖z‖ ^ 2) hij
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hd _)),
      mul_pow, norm_star] at hnorm
    exact hnorm
  have hReBA : Complex.re (Matrix.trace (Zᴴ * Z * Matrix.diagonal (fun i => (((d i) ^ p : ℝ) : ℂ)))) =
      ∑ i : ι, ∑ j : ι, ‖Z i j‖ ^ 2 * (d j) ^ p := by
    rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.conjTranspose_apply]
    have hmul : star (Z i j) * Z i j = ((‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; norm_cast
    rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hReAB : Complex.re (Matrix.trace (Z * Zᴴ * Matrix.diagonal (fun i => (((d i) ^ p : ℝ) : ℂ)))) =
      ∑ i : ι, ∑ j : ι, ‖Z i j‖ ^ 2 * (d i) ^ p := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_apply]
    have hmul : Z i j * star (Z i j) = ((‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; norm_cast
    rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hReBA, hReAB]
  have hdiff : 0 ≤ ∑ i : ι, ∑ j : ι, ‖Z i j‖ ^ 2 * ((d i) ^ p - (d j) ^ p) := by
    have h2 : 2 * (∑ i : ι, ∑ j : ι, ‖Z i j‖ ^ 2 * ((d i) ^ p - (d j) ^ p)) =
        ∑ i : ι, ∑ j : ι, (‖Z i j‖ ^ 2 - ‖Z j i‖ ^ 2) * ((d i) ^ p - (d j) ^ p) := by
      have hswap : ∑ i : ι, ∑ j : ι, ‖Z j i‖ ^ 2 * ((d i) ^ p - (d j) ^ p) =
          -(∑ i : ι, ∑ j : ι, ‖Z i j‖ ^ 2 * ((d i) ^ p - (d j) ^ p)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hsub : ∑ i : ι, ∑ j : ι, (‖Z i j‖ ^ 2 - ‖Z j i‖ ^ 2) * ((d i) ^ p - (d j) ^ p) =
          (∑ i : ι, ∑ j : ι, ‖Z i j‖ ^ 2 * ((d i) ^ p - (d j) ^ p)) -
          (∑ i : ι, ∑ j : ι, ‖Z j i‖ ^ 2 * ((d i) ^ p - (d j) ^ p)) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι,
        (‖Z i j‖ ^ 2 - ‖Z j i‖ ^ 2) * ((d i) ^ p - (d j) ^ p) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      have hdj2 : 0 < (d j) ^ 2 := sq_pos_of_pos (hd j)
      have hterm : ‖Z i j‖ ^ 2 - ‖Z j i‖ ^ 2 =
          (‖Z j i‖ ^ 2 / (d j) ^ 2) * ((d i) ^ 2 - (d j) ^ 2) := by
        have h := hZnorm i j
        have hmul : (‖Z i j‖ ^ 2 - ‖Z j i‖ ^ 2) * (d j) ^ 2 =
            ‖Z j i‖ ^ 2 * ((d i) ^ 2 - (d j) ^ 2) := by
          linear_combination h
        rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hdj2)]
        exact hmul
      rw [hterm, mul_assoc]
      refine mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hdj2)) ?_
      rcases le_total (d j) (d i) with hle | hle
      · refine mul_nonneg ?_ ?_
        · exact sub_nonneg.mpr (pow_le_pow_left₀ (le_of_lt (hd j)) hle 2)
        · exact sub_nonneg.mpr (Real.rpow_le_rpow (le_of_lt (hd j)) hle (le_of_lt hp))
      · refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_
        · exact sub_nonpos.mpr (pow_le_pow_left₀ (le_of_lt (hd i)) hle 2)
        · exact sub_nonpos.mpr (Real.rpow_le_rpow (le_of_lt (hd i)) hle (le_of_lt hp))
    linarith
  have hsplit : ∑ i : ι, ∑ j : ι, ‖Z i j‖ ^ 2 * ((d i) ^ p - (d j) ^ p) =
      (∑ i : ι, ∑ j : ι, ‖Z i j‖ ^ 2 * (d i) ^ p) -
      (∑ i : ι, ∑ j : ι, ‖Z i j‖ ^ 2 * (d j) ^ p) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

-- Step 1: Trace inequality for positive definite matrices on any finite type
private lemma linDet_trace_ineq_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) {p : ℝ} (hp : 0 < p) :
    Complex.re (Matrix.trace (A⁻¹ * linDet_absPow (B * A) p * A⁻¹)) ≤
      Complex.re (Matrix.trace (A⁻¹ * linDet_absPow (A * B) p * A⁻¹)) := by
  have hAherm : Aᴴ = A := hA.isHermitian.eq
  have hBherm : Bᴴ = B := hB.isHermitian.eq
  have hAunit : IsUnit A := hA.isUnit
  have hBunit : IsUnit B := hB.isUnit
  have hABunit : IsUnit (A * B) := hAunit.mul hBunit
  have hAinv_mul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (Matrix.isUnit_iff_isUnit_det A |>.mp hAunit)
  have hAinv_herm : (A⁻¹)ᴴ = A⁻¹ := hA.inv.isHermitian.eq
  let HAB : Matrix ι ι ℂ := (A * B)ᴴ * (A * B)
  let HBA : Matrix ι ι ℂ := (B * A)ᴴ * (B * A)
  have hHAB_pd : HAB.PosDef := by
    have h1 : (1 : Matrix ι ι ℂ).PosDef := Matrix.PosDef.one
    have hinj : Function.Injective (A * B).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr hABunit
    simpa [HAB] using h1.conjTranspose_mul_mul_same hinj
  have hHAB_herm : HAB.IsHermitian := hHAB_pd.isHermitian
  let V : Matrix ι ι ℂ := (hHAB_herm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV1 : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hHAB_herm.eigenvectorUnitary.2
  have hV2 : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hHAB_herm.eigenvectorUnitary.2
  let lam : ι → ℝ := hHAB_herm.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := fun i => hHAB_pd.eigenvalues_pos i
  let d : ι → ℝ := fun i => Real.sqrt (lam i)
  have hd_pos : ∀ i, 0 < d i := fun i => Real.sqrt_pos.mpr (hlam_pos i)
  have hHAB_spec : HAB = V * Matrix.diagonal (fun i => (lam i : ℂ)) * Vᴴ := by
    have hs := hHAB_herm.spectral_theorem
    simpa [V, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  let S : Matrix ι ι ℂ := V * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ
  let Sinv : Matrix ι ι ℂ := V * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Vᴴ
  have hS_herm : Sᴴ = S := by
    show (V * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hSinv_herm : Sinvᴴ = Sinv := by
    show (V * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Vᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hS_mul_Sinv : S * Sinv = 1 := by
    have hdiag : Matrix.diagonal (fun i => (d i : ℂ)) *
        Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        have hne : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hd_pos i))
        simp [hne]
      · simp [h]
    calc S * Sinv
        = V * Matrix.diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) *
            Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Vᴴ := by simp only [S, Sinv, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => (d i : ℂ)) *
            Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ))) * Vᴴ := by
          rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hV2]
  have hSinv_mul_S : Sinv * S = 1 := mul_eq_one_comm.mp hS_mul_Sinv
  have hS_sq : S * S = HAB := by
    have hdiag : Matrix.diagonal (fun i => (d i : ℂ)) *
        Matrix.diagonal (fun i => (d i : ℂ)) = Matrix.diagonal (fun i => (lam i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; norm_cast; exact Real.mul_self_sqrt (le_of_lt (hlam_pos i))
    calc S * S
        = V * Matrix.diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) *
            Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ := by simp only [S, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => (d i : ℂ)) *
            Matrix.diagonal (fun i => (d i : ℂ))) * Vᴴ := by
          rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = HAB := by rw [hdiag, ← hHAB_spec]
  let U : Matrix ι ι ℂ := A * B * Sinv
  have hU1 : Uᴴ * U = 1 := by
    have hUconj : Uᴴ = Sinv * (A * B)ᴴ := by
      show (A * B * Sinv)ᴴ = _
      rw [Matrix.conjTranspose_mul, hSinv_herm]
    calc Uᴴ * U
        = Sinv * ((A * B)ᴴ * (A * B)) * Sinv := by rw [hUconj]; simp only [U, Matrix.mul_assoc]
      _ = (Sinv * S) * (S * Sinv) := by change Sinv * HAB * Sinv = _; rw [← hS_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSinv_mul_S, hS_mul_Sinv, Matrix.one_mul]
  have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
  have hUHABU : U * HAB * Uᴴ = HBA := by
    have hUconj : Uᴴ = Sinv * (A * B)ᴴ := by
      show (A * B * Sinv)ᴴ = _
      rw [Matrix.conjTranspose_mul, hSinv_herm]
    calc U * HAB * Uᴴ
        = A * B * (Sinv * S) * (S * Sinv) * (A * B)ᴴ := by
          rw [hUconj, ← hS_sq]; simp only [U, Matrix.mul_assoc]
      _ = (A * B) * (A * B)ᴴ := by rw [hSinv_mul_S, hS_mul_Sinv, Matrix.mul_one, Matrix.mul_one]
      _ = HBA := by
          show (A * B) * (A * B)ᴴ = (B * A)ᴴ * (B * A)
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAherm, hBherm]
  let Dp : Matrix ι ι ℂ := Matrix.diagonal (fun i => (((d i) ^ p : ℝ) : ℂ))
  have habsAB : linDet_absPow (A * B) p = V * Dp * Vᴴ := by
    unfold linDet_absPow
    change cfc (fun x : ℝ => (Real.sqrt x) ^ p) HAB = _
    rw [hHAB_herm.cfc_eq]
    simp [Matrix.IsHermitian.cfc, V, d, lam, Dp, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]
  have habsBA : linDet_absPow (B * A) p = U * linDet_absPow (A * B) p * Uᴴ := by
    unfold linDet_absPow
    change cfc (fun x : ℝ => (Real.sqrt x) ^ p) HBA =
      U * cfc (fun x : ℝ => (Real.sqrt x) ^ p) HAB * Uᴴ
    rw [← hUHABU]
    exact linDet_cfc_conj_unitary hHAB_herm hU1 hU2 _
  have hB_eq : A⁻¹ * U * S = B := by
    calc A⁻¹ * U * S
        = (A⁻¹ * A) * B * (Sinv * S) := by simp only [U, Matrix.mul_assoc]
      _ = B := by rw [hAinv_mul, hSinv_mul_S, Matrix.one_mul, Matrix.mul_one]
  have hsym : A⁻¹ * U * S = S * Uᴴ * A⁻¹ := by
    calc A⁻¹ * U * S = B := hB_eq
      _ = Bᴴ := hBherm.symm
      _ = (A⁻¹ * U * S)ᴴ := by rw [hB_eq]
      _ = S * Uᴴ * A⁻¹ := by
          rw [Matrix.conjTranspose_mul (A⁻¹ * U) S, Matrix.conjTranspose_mul A⁻¹ U,
            hS_herm, hAinv_herm]
          simp only [S, Matrix.mul_assoc]
  let Z : Matrix ι ι ℂ := Vᴴ * A⁻¹ * U * V
  have hZconj : Zᴴ = Vᴴ * Uᴴ * A⁻¹ * V := by
    change (Vᴴ * A⁻¹ * U * V)ᴴ = _
    rw [Matrix.conjTranspose_mul (Vᴴ * A⁻¹ * U) V, Matrix.conjTranspose_mul (Vᴴ * A⁻¹) U,
      Matrix.conjTranspose_mul Vᴴ A⁻¹, Matrix.conjTranspose_conjTranspose, hAinv_herm]
    simp only [Matrix.mul_assoc]
  have hZsym : Z * Matrix.diagonal (fun i => (d i : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) * Zᴴ := by
    have h1 : Vᴴ * (A⁻¹ * U * S) * V = Vᴴ * (S * Uᴴ * A⁻¹) * V := by rw [hsym]
    have hL : Vᴴ * (A⁻¹ * U * S) * V = Z * Matrix.diagonal (fun i => (d i : ℂ)) := by
      calc Vᴴ * (A⁻¹ * U * S) * V
          = Z * Matrix.diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) := by
            simp only [Z, S, Matrix.mul_assoc]
        _ = Z * Matrix.diagonal (fun i => (d i : ℂ)) := by rw [hV1, Matrix.mul_one]
    have hR : Vᴴ * (S * Uᴴ * A⁻¹) * V = Matrix.diagonal (fun i => (d i : ℂ)) * Zᴴ := by
      calc Vᴴ * (S * Uᴴ * A⁻¹) * V
          = (Vᴴ * V) * Matrix.diagonal (fun i => (d i : ℂ)) * (Vᴴ * Uᴴ * A⁻¹ * V) := by
            simp only [S, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (d i : ℂ)) * Zᴴ := by
            rw [hV1, Matrix.one_mul, ← hZconj]
    rw [← hL, ← hR, h1]
  have hTrBA : Matrix.trace (A⁻¹ * linDet_absPow (B * A) p * A⁻¹) =
      Matrix.trace (Zᴴ * Z * Dp) := by
    rw [habsBA, habsAB]
    have hprod : Zᴴ * Z = (Vᴴ * Uᴴ * A⁻¹) * (A⁻¹ * U * V) := by
      rw [hZconj]
      calc (Vᴴ * Uᴴ * A⁻¹ * V) * (Vᴴ * A⁻¹ * U * V)
          = Vᴴ * Uᴴ * A⁻¹ * (V * Vᴴ) * A⁻¹ * U * V := by simp only [Matrix.mul_assoc]
        _ = (Vᴴ * Uᴴ * A⁻¹) * (A⁻¹ * U * V) := by rw [hV2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    calc Matrix.trace (A⁻¹ * (U * (V * Dp * Vᴴ) * Uᴴ) * A⁻¹)
        = Matrix.trace ((A⁻¹ * U * V) * Dp * (Vᴴ * Uᴴ * A⁻¹)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Vᴴ * Uᴴ * A⁻¹) * (A⁻¹ * U * V) * Dp) := by
          rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (Zᴴ * Z * Dp) := by rw [← hprod]
  have hTrAB : Matrix.trace (A⁻¹ * linDet_absPow (A * B) p * A⁻¹) =
      Matrix.trace (Z * Zᴴ * Dp) := by
    rw [habsAB]
    have hprod : Z * Zᴴ = (Vᴴ * A⁻¹) * (A⁻¹ * V) := by
      rw [hZconj]
      calc (Vᴴ * A⁻¹ * U * V) * (Vᴴ * Uᴴ * A⁻¹ * V)
          = Vᴴ * A⁻¹ * (U * (V * Vᴴ) * Uᴴ) * A⁻¹ * V := by simp only [Matrix.mul_assoc]
        _ = (Vᴴ * A⁻¹) * (A⁻¹ * V) := by
          rw [hV2, Matrix.mul_one, hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    calc Matrix.trace (A⁻¹ * (V * Dp * Vᴴ) * A⁻¹)
        = Matrix.trace ((A⁻¹ * V) * Dp * (Vᴴ * A⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Vᴴ * A⁻¹) * (A⁻¹ * V) * Dp) := by rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (Z * Zᴴ * Dp) := by rw [← hprod]
  rw [hTrBA, hTrAB]
  exact linDet_trace_ineq_from_sym Z d hd_pos hp hZsym

-- Step 2: k-th compound matrix C_k
private abbrev LinDetIdx (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

private def linDet_emb {n k : ℕ} (s : LinDetIdx n k) : Fin k ↪o Fin n :=
  s.1.orderEmbOfFin s.2

private def linDet_compound {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (LinDetIdx n k) (LinDetIdx n k) ℂ :=
  Matrix.of fun s t => (M.submatrix (linDet_emb s) (linDet_emb t)).det

private lemma linDet_compound_one {n : ℕ} (k : ℕ) :
    linDet_compound k (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext s t
  simp only [linDet_compound, Matrix.of_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    have hsub : ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix (linDet_emb s) (linDet_emb s)) = 1 := by
      ext i j
      simp [Matrix.one_apply, (linDet_emb s).injective.eq_iff]
    rw [hsub, Matrix.det_one]
    simp
  · have hnot : ¬ s.1 ⊆ t.1 := by
      intro hsub
      exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t.2])))
    rcases Finset.not_subset.mp hnot with ⟨x, hxs, hxt⟩
    have hmem : x ∈ Set.range (linDet_emb s) := by
      rw [linDet_emb, Finset.range_orderEmbOfFin]
      exact hxs
    rcases hmem with ⟨i, hi⟩
    have hrow : ∀ j, ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix (linDet_emb s) (linDet_emb t)) i j = 0 := by
      intro j
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      rw [ite_eq_right_iff]
      intro heq
      exfalso
      apply hxt
      rw [← hi, heq]
      exact Finset.orderEmbOfFin_mem t.1 t.2 j
    rw [ite_eq_right_iff.mpr (fun h => (hst h).elim)]
    exact Matrix.det_eq_zero_of_row_eq_zero i hrow

private lemma linDet_compound_conjTranspose {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    linDet_compound k Mᴴ = (linDet_compound k M)ᴴ := by
  ext s t
  simp only [linDet_compound, Matrix.of_apply, Matrix.conjTranspose_apply, ← Matrix.det_conjTranspose]
  rfl

private lemma linDet_compound_diagonal {n : ℕ} (k : ℕ) (d : Fin n → ℂ) :
    linDet_compound k (Matrix.diagonal d) =
      Matrix.diagonal (fun s => ∏ i : Fin k, d (linDet_emb s i)) := by
  ext s t
  simp only [linDet_compound, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    have hsub : (Matrix.diagonal d).submatrix (linDet_emb s) (linDet_emb s) =
        Matrix.diagonal (fun i => d (linDet_emb s i)) := by
      ext i j
      simp [Matrix.diagonal_apply, (linDet_emb s).injective.eq_iff]
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), hsub, Matrix.det_diagonal]
  · have hnot : ¬ s.1 ⊆ t.1 := by
      intro hsub
      exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t.2])))
    rcases Finset.not_subset.mp hnot with ⟨x, hxs, hxt⟩
    have hmem : x ∈ Set.range (linDet_emb s) := by
      rw [linDet_emb, Finset.range_orderEmbOfFin]
      exact hxs
    rcases hmem with ⟨i, hi⟩
    have hrow : ∀ j, ((Matrix.diagonal d).submatrix (linDet_emb s) (linDet_emb t)) i j = 0 := by
      intro j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
      rw [ite_eq_right_iff]
      intro heq
      exfalso
      apply hxt
      rw [← hi, heq]
      exact Finset.orderEmbOfFin_mem t.1 t.2 j
    rw [ite_eq_right_iff.mpr (fun h => (hst h).elim)]
    exact Matrix.det_eq_zero_of_row_eq_zero i hrow

-- Cauchy-Binet: compound k (X * Y) = compound k X * compound k Y
private lemma linDet_compound_mul {n : ℕ} (k : ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    linDet_compound k (X * Y) = linDet_compound k X * linDet_compound k Y := by
  ext s t
  simp only [linDet_compound, Matrix.of_apply, Matrix.mul_apply]
  let f : Fin k → Fin n := linDet_emb s
  let g : Fin k → Fin n := linDet_emb t
  have hexpand : ((X * Y).submatrix f g).det =
      ∑ φ : Fin k → Fin n, (∏ i : Fin k, X (f i) (φ i)) * (Y.submatrix φ g).det := by
    have hrow : (X * Y).submatrix f g =
        Matrix.of (fun i => ∑ r : Fin n, X (f i) r • (fun j => Y r (g j))) := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change Matrix.detRowAlternating ((X * Y).submatrix f g) = _
    rw [hrow]
    have hms := Matrix.detRowAlternating.toMultilinearMap.map_sum_finset
      (fun i r => X (f i) r • (fun j => Y r (g j)))
      (fun _ => (Finset.univ : Finset (Fin n)))
    change Matrix.detRowAlternating.toMultilinearMap
      (fun i => ∑ r ∈ (Finset.univ : Finset (Fin n)), X (f i) r • (fun j => Y r (g j))) = _
    rw [hms]
    have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin n))) = Finset.univ := by
      ext φ; simp
    rw [hpi]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hsmul := Matrix.detRowAlternating.toMultilinearMap.map_smul_univ
      (fun i => X (f i) (φ i)) (fun i j => Y (φ i) (g j))
    exact hsmul
  rw [hexpand]
  have hfilter : ∑ φ : Fin k → Fin n, (∏ i : Fin k, X (f i) (φ i)) * (Y.submatrix φ g).det =
      ∑ φ ∈ Finset.univ.filter Function.Injective,
        (∏ i : Fin k, X (f i) (φ i)) * (Y.submatrix φ g).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hnot => ?_
    have hni : ¬ Function.Injective φ := by simpa using hnot
    rw [Function.Injective] at hni
    push Not at hni
    rcases hni with ⟨i, j, hφ, hij⟩
    have hzero : (Y.submatrix φ g).det = 0 :=
      Matrix.det_zero_of_row_eq hij (by ext r; simp [Matrix.submatrix_apply, hφ])
    rw [hzero, mul_zero]
  rw [hfilter]
  let pack : LinDetIdx n k × Equiv.Perm (Fin k) → (Fin k → Fin n) :=
    fun p => fun i => linDet_emb p.1 (p.2 i)
  have hpack_mem : ∀ p : LinDetIdx n k × Equiv.Perm (Fin k),
      pack p ∈ Finset.univ.filter Function.Injective := by
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pack]
    exact (linDet_emb p.1).injective.comp p.2.injective
  have hpack_inj : Function.Injective pack := by
    intro ⟨u₁, σ₁⟩ ⟨u₂, σ₂⟩ h
    have hrange : u₁.1 = u₂.1 := by
      have hr : Set.range (pack (u₁, σ₁)) = Set.range (pack (u₂, σ₂)) := by rw [h]
      have hr1 : Set.range (pack (u₁, σ₁)) = (u₁.1 : Set (Fin n)) := by
        ext x
        simp only [Set.mem_range, pack, Finset.mem_coe]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem u₁.1 u₁.2 (σ₁ i)
        · intro hx
          have hmem : x ∈ Set.range (linDet_emb u₁) := by
            rw [linDet_emb, Finset.range_orderEmbOfFin]; exact hx
          rcases hmem with ⟨j, rfl⟩
          exact ⟨σ₁.symm j, by simp⟩
      have hr2 : Set.range (pack (u₂, σ₂)) = (u₂.1 : Set (Fin n)) := by
        ext x
        simp only [Set.mem_range, pack, Finset.mem_coe]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem u₂.1 u₂.2 (σ₂ i)
        · intro hx
          have hmem : x ∈ Set.range (linDet_emb u₂) := by
            rw [linDet_emb, Finset.range_orderEmbOfFin]; exact hx
          rcases hmem with ⟨j, rfl⟩
          exact ⟨σ₂.symm j, by simp⟩
      rw [hr1, hr2] at hr
      exact Finset.coe_injective hr
    have hu : u₁ = u₂ := Subtype.ext hrange
    subst hu
    have hσ : σ₁ = σ₂ := by
      ext i
      have hi := congr_fun h i
      exact congr_arg Fin.val ((linDet_emb u₁).injective hi)
    rw [hσ]
  have hpack_surj : ∀ φ ∈ Finset.univ.filter Function.Injective,
      ∃ p : LinDetIdx n k × Equiv.Perm (Fin k), pack p = φ := by
    intro φ hφ
    have hinj : Function.Injective φ := (Finset.mem_filter.mp hφ).2
    let uSet : Finset (Fin n) := Finset.univ.image φ
    have hcard : uSet.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let u : LinDetIdx n k := ⟨uSet, hcard⟩
    have hbij : ∀ i : Fin k, ∃ j : Fin k, linDet_emb u j = φ i := by
      intro i
      have hmem : φ i ∈ Set.range (linDet_emb u) := by
        rw [linDet_emb, Finset.range_orderEmbOfFin]
        exact Finset.mem_image_of_mem φ (Finset.mem_univ i)
      exact hmem
    choose σfun hσfun using hbij
    have hσinj : Function.Injective σfun := by
      intro i₁ i₂ heq
      apply hinj
      rw [← hσfun i₁, ← hσfun i₂, heq]
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσinj)
    refine ⟨(u, σ), ?_⟩
    funext i
    exact hσfun i
  have hbij_sum :
      ∑ φ ∈ Finset.univ.filter Function.Injective,
        (∏ i : Fin k, X (f i) (φ i)) * (Y.submatrix φ g).det =
      ∑ p : LinDetIdx n k × Equiv.Perm (Fin k),
        (∏ i : Fin k, X (f i) (pack p i)) * (Y.submatrix (pack p) g).det := by
    symm
    refine Finset.sum_nbij pack (fun p _ => hpack_mem p)
      (fun p₁ _ p₂ _ h => hpack_inj h)
      (fun φ hφ => by rcases hpack_surj φ hφ with ⟨p, rfl⟩; exact ⟨p, Finset.mem_univ p, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hdetX : (X.submatrix f (linDet_emb u)).det =
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin k, X (f i) (linDet_emb u (σ i)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  rw [hdetX, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hperm : (Y.submatrix (pack (u, σ)) g).det =
      (Equiv.Perm.sign σ : ℂ) * (Y.submatrix (linDet_emb u) g).det := by
    have hsub : Y.submatrix (pack (u, σ)) g = (Y.submatrix (linDet_emb u) g).submatrix σ id := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute]
  rw [hperm]
  simp only [pack]
  ring

private lemma linDet_compound_inv {n : ℕ} (k : ℕ) {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) :
    linDet_compound k M⁻¹ = (linDet_compound k M)⁻¹ := by
  have hmul : linDet_compound k M * linDet_compound k M⁻¹ = 1 := by
    rw [← linDet_compound_mul, Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM),
      linDet_compound_one]
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma linDet_compound_posDef {n : ℕ} (k : ℕ) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) : (linDet_compound k M).PosDef := by
  let V : Matrix (Fin n) (Fin n) ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hV1 : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hM.isHermitian.eigenvectorUnitary.2
  have hV2 : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hM.isHermitian.eigenvectorUnitary.2
  let lam : Fin n → ℝ := hM.isHermitian.eigenvalues
  have hspec : M = V * Matrix.diagonal (fun i => (lam i : ℂ)) * Vᴴ := by
    have hs := hM.isHermitian.spectral_theorem
    simpa [V, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  let CV : Matrix (LinDetIdx n k) (LinDetIdx n k) ℂ := linDet_compound k V
  let D : Matrix (LinDetIdx n k) (LinDetIdx n k) ℂ :=
    Matrix.diagonal (fun s : LinDetIdx n k => ((∏ i : Fin k, lam (linDet_emb s i) : ℝ) : ℂ))
  have hcomp : linDet_compound k M = CV * D * CVᴴ := by
    conv_lhs => rw [hspec]
    rw [linDet_compound_mul, linDet_compound_mul, linDet_compound_conjTranspose,
      linDet_compound_diagonal]
    congr 2; ext s; simp [D]
  have hCV2 : CV * CVᴴ = 1 := by
    change linDet_compound k V * (linDet_compound k V)ᴴ = 1
    rw [← linDet_compound_conjTranspose, ← linDet_compound_mul, hV2, linDet_compound_one]
  have hD_pd : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro s
    have hpos : 0 < ∏ i : Fin k, lam (linDet_emb s i) :=
      Finset.prod_pos fun i _ => hM.eigenvalues_pos (linDet_emb s i)
    exact RCLike.ofReal_pos.mpr hpos
  rw [hcomp, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD_pd.isHermitian.eq, Matrix.mul_assoc]
  · have hy_ne : CVᴴ *ᵥ x ≠ 0 := by
      intro hy
      apply hx
      calc x = (1 : Matrix (LinDetIdx n k) (LinDetIdx n k) ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (CV * CVᴴ) *ᵥ x := by rw [hCV2]
        _ = CV *ᵥ (CVᴴ *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy, Matrix.mulVec_zero]
    have hq : star x ⬝ᵥ ((CV * D * CVᴴ) *ᵥ x) =
        star (CVᴴ *ᵥ x) ⬝ᵥ (D *ᵥ (CVᴴ *ᵥ x)) := by
      calc star x ⬝ᵥ ((CV * D * CVᴴ) *ᵥ x)
          = star x ⬝ᵥ (CV *ᵥ (D *ᵥ (CVᴴ *ᵥ x))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star x ᵥ* CV) ⬝ᵥ (D *ᵥ (CVᴴ *ᵥ x)) := by rw [Matrix.dotProduct_mulVec]
        _ = star (CVᴴ *ᵥ x) ⬝ᵥ (D *ᵥ (CVᴴ *ᵥ x)) := by
            congr 1; ext i
            simp [Matrix.vecMul, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, mul_comm]
    rw [hq]
    exact hD_pd.dotProduct_mulVec_pos hy_ne

private lemma linDet_compound_absPow {n : ℕ} (k : ℕ) (X : Matrix (Fin n) (Fin n) ℂ)
    {p : ℝ} (_hp : 0 < p) :
    linDet_compound k (linDet_absPow X p) = linDet_absPow (linDet_compound k X) p := by
  have hH : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  let V : Matrix (Fin n) (Fin n) ℂ := (hH.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hV1 : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hH.isHermitian.eigenvectorUnitary.2
  have hV2 : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hH.isHermitian.eigenvectorUnitary.2
  let lam : Fin n → ℝ := hH.isHermitian.eigenvalues
  have hspec : Xᴴ * X = V * Matrix.diagonal (fun i => (lam i : ℂ)) * Vᴴ := by
    have hs := hH.isHermitian.spectral_theorem
    simpa [V, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hL : linDet_absPow X p =
      V * Matrix.diagonal (fun i => (((Real.sqrt (lam i)) ^ p : ℝ) : ℂ)) * Vᴴ := by
    unfold linDet_absPow
    rw [hH.isHermitian.cfc_eq]
    simp [Matrix.IsHermitian.cfc, V, lam, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]
  have hCV1 : (linDet_compound k V)ᴴ * linDet_compound k V = 1 := by
    rw [← linDet_compound_conjTranspose, ← linDet_compound_mul, hV1, linDet_compound_one]
  have hCV2 : linDet_compound k V * (linDet_compound k V)ᴴ = 1 := by
    rw [← linDet_compound_conjTranspose, ← linDet_compound_mul, hV2, linDet_compound_one]
  have hCXH : (linDet_compound k X)ᴴ * linDet_compound k X =
      linDet_compound k V *
        Matrix.diagonal (fun s : LinDetIdx n k => ((∏ i : Fin k, lam (linDet_emb s i) : ℝ) : ℂ)) *
        (linDet_compound k V)ᴴ := by
    rw [← linDet_compound_conjTranspose, ← linDet_compound_mul, hspec,
      linDet_compound_mul, linDet_compound_mul, linDet_compound_conjTranspose,
      linDet_compound_diagonal]
    congr 2; ext s; simp
  have hDherm : (Matrix.diagonal (fun s : LinDetIdx n k =>
      ((∏ i : Fin k, lam (linDet_emb s i) : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; ext s; simp
  rw [hL, linDet_compound_mul, linDet_compound_mul, linDet_compound_conjTranspose,
    linDet_compound_diagonal]
  unfold linDet_absPow
  rw [hCXH, linDet_cfc_conj_unitary hDherm hCV1 hCV2, linDet_cfc_diagonal]
  have hdiag : Matrix.diagonal (fun s : LinDetIdx n k => ∏ i : Fin k, (((Real.sqrt (lam (linDet_emb s i))) ^ p : ℝ) : ℂ)) =
      Matrix.diagonal (fun s : LinDetIdx n k => (((Real.sqrt (∏ i : Fin k, lam (linDet_emb s i))) ^ p : ℝ) : ℂ)) := by
    congr 1
    ext s
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ lam (linDet_emb s i) :=
      fun i _ => hH.eigenvalues_nonneg (linDet_emb s i)
    have hnn_sqrt : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ Real.sqrt (lam (linDet_emb s i)) :=
      fun i _ => Real.sqrt_nonneg _
    have hprod : (Real.sqrt (∏ i : Fin k, lam (linDet_emb s i))) ^ p =
        ∏ i : Fin k, (Real.sqrt (lam (linDet_emb s i))) ^ p := by
      rw [Real.sqrt_prod _ hnn, ← Real.finsetProd_rpow _ _ hnn_sqrt]
    rw [hprod]
    simp
  rw [hdiag]

private lemma linDet_det_one_add_eq_sum_trace_compound {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.det (1 + M) = ∑ k ∈ Finset.range (n + 1), Matrix.trace (linDet_compound k M) := by
  have hsum : Matrix.det (1 + M) =
      ∑ s : Finset (Fin n),
        (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by
    rw [add_comm]
    change Matrix.detRowAlternating (fun i => M i + (1 : Matrix (Fin n) (Fin n) ℂ) i) = _
    have hadd : (fun i => M i + (1 : Matrix (Fin n) (Fin n) ℂ) i) =
        (fun i => M i) + (fun i => (1 : Matrix (Fin n) (Fin n) ℂ) i) := rfl
    rw [hadd, Matrix.detRowAlternating.map_add_univ]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact Matrix.det_piecewise_one_eq_submatrix_det M s
  rw [hsum]
  have hpart : ∑ s : Finset (Fin n),
      (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det =
      ∑ k ∈ Finset.range (n + 1),
        ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = k),
          (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset (Fin n) => s.card)]
    intro s _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by simpa using s.card_le_univ)
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.trace, Matrix.diag_apply, linDet_compound, Matrix.of_apply]
  symm
  refine Finset.sum_nbij (fun s : LinDetIdx n k => s.1)
    (fun s _ => by simp [s.2])
    (fun s₁ _ s₂ _ h => Subtype.ext h)
    (fun s hs => ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
    fun s _ => ?_
  let e : Fin k ≃ s.1 := (s.1.orderIsoOfFin s.2).toEquiv
  have hsub : M.submatrix (linDet_emb s) (linDet_emb s) =
      (M.submatrix (Subtype.val : s.1 → Fin n) (Subtype.val : s.1 → Fin n)).submatrix e e := by
    ext i j; rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

private lemma linDet_posDef_case {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {p : ℝ} (hp : 0 < p) :
    Complex.re (Matrix.det (A ^ 2 + linDet_absPow (B * A) p)) ≤
      Complex.re (Matrix.det (A ^ 2 + linDet_absPow (A * B) p)) := by
  have hAunit : IsUnit A := hA.isUnit
  have hA_mul_inv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (Matrix.isUnit_iff_isUnit_det A |>.mp hAunit)
  have hAinv_mul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (Matrix.isUnit_iff_isUnit_det A |>.mp hAunit)
  have hfactor : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      Matrix.det (A ^ 2 + M) = (Matrix.det A) ^ 2 * Matrix.det (1 + A⁻¹ * M * A⁻¹) := by
    intro M
    have hmul : A * (1 + A⁻¹ * M * A⁻¹) * A = A ^ 2 + M := by
      calc A * (1 + A⁻¹ * M * A⁻¹) * A
          = A * 1 * A + (A * A⁻¹) * M * (A⁻¹ * A) := by
            simp [mul_add, add_mul, Matrix.mul_assoc]
        _ = A ^ 2 + M := by
            rw [hA_mul_inv, hAinv_mul]
            simp [sq]
    rw [← hmul, Matrix.det_mul, Matrix.det_mul]
    ring
  rw [hfactor, hfactor]
  have hdetA_eq : Matrix.det A = ((∏ i : Fin n, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    simp
  let dA : ℝ := ∏ i : Fin n, hA.isHermitian.eigenvalues i
  have hre : ∀ z : ℂ, Complex.re ((Matrix.det A) ^ 2 * z) = dA ^ 2 * Complex.re z := by
    intro z
    rw [hdetA_eq]
    have : ((dA : ℂ) ^ 2) = ((dA ^ 2 : ℝ) : ℂ) := by norm_cast
    rw [this, Complex.re_ofReal_mul]
  rw [hre, hre]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg dA)
  rw [linDet_det_one_add_eq_sum_trace_compound, linDet_det_one_add_eq_sum_trace_compound,
    Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hC : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      linDet_compound k (A⁻¹ * linDet_absPow X p * A⁻¹) =
        (linDet_compound k A)⁻¹ * linDet_absPow (linDet_compound k X) p *
          (linDet_compound k A)⁻¹ := by
    intro X
    rw [linDet_compound_mul, linDet_compound_mul, linDet_compound_inv k hAunit,
      linDet_compound_absPow k X hp]
  rw [hC (B * A), hC (A * B), linDet_compound_mul, linDet_compound_mul]
  exact linDet_trace_ineq_posDef (linDet_compound_posDef k hA) (linDet_compound_posDef k hB) hp

-- Step 3: Continuity of X ↦ linDet_absPow X p and limit ε → 0⁺
private lemma linDet_cfc_polynomial {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (P : Polynomial ℝ) :
    cfc (fun x : ℝ => P.eval x) M = Polynomial.aeval M P := by
  let lam : Fin n → ℝ := hM.eigenvalues
  have hspec : M = Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hM.eigenvectorUnitary
      (Matrix.diagonal (fun i => (lam i : ℂ))) := hM.spectral_theorem
  rw [hM.cfc_eq]
  change Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hM.eigenvectorUnitary
    (Matrix.diagonal (fun i => ((P.eval (lam i) : ℝ) : ℂ))) = Polynomial.aeval M P
  let φ : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hM.eigenvectorUnitary).toAlgEquiv.toAlgHom.restrictScalars ℝ
  have h1 : Polynomial.aeval M P = φ (Polynomial.aeval (Matrix.diagonal (fun i => (lam i : ℂ))) P) := by
    rw [← Polynomial.aeval_algHom_apply φ (Matrix.diagonal (fun i => (lam i : ℂ))) P]
    exact congr_arg (fun X => Polynomial.aeval X P) hspec
  rw [h1]
  change φ (Matrix.diagonal (fun i => ((P.eval (lam i) : ℝ) : ℂ))) = _
  congr 1
  let ψ : (Fin n → ℝ) →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun g => Matrix.diagonal (fun i => (g i : ℂ))
      map_one' := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
      map_mul' := fun g₁ g₂ => by rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; simp
      map_zero' := by ext i j; simp
      map_add' := fun g₁ g₂ => by ext i j; by_cases h : i = j <;> simp [h]
      commutes' := fun r => by
        ext i j; by_cases h : i = j <;> simp [h, Algebra.algebraMap_eq_smul_one] }
  have h2 : Polynomial.aeval (Matrix.diagonal (fun i => (lam i : ℂ))) P =
      ψ (Polynomial.aeval lam P) := by
    rw [← Polynomial.aeval_algHom_apply ψ lam P]
    rfl
  rw [h2]
  change Matrix.diagonal (fun i => ((P.eval (lam i) : ℝ) : ℂ)) =
    Matrix.diagonal (fun i => ((Polynomial.aeval lam P) i : ℂ))
  congr 1
  ext i
  congr 1
  simp [Polynomial.aeval_def]

private lemma linDet_continuous_aeval {n : ℕ} (P : Polynomial ℝ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => Polynomial.aeval M P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun M : Matrix (Fin n) (Fin n) ℂ => Polynomial.aeval M (p + q)) =
        fun M => Polynomial.aeval M p + Polynomial.aeval M q := by
      funext M; exact map_add (Polynomial.aeval M) p q
    rw [hfun]
    exact hp.add hq
  | monomial k a =>
    have h : (fun M : Matrix (Fin n) (Fin n) ℂ =>
        Polynomial.aeval M (Polynomial.monomial k a)) =
        fun M => a • M ^ k := by
      funext M
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [h]
    exact (continuous_pow k).const_smul a

private lemma linDet_continuous_absPow {n : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => linDet_absPow X p) := by
  apply continuous_matrix
  intro i j
  rw [continuous_iff_continuousAt]
  intro X₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let R0 : ℝ := ∑ a : Fin n, ∑ b : Fin n, (‖X₀ a b‖ + 1) ^ 2
  let R : ℝ := max R0 1
  have hfp_cont : ContinuousOn (fun x : ℝ => (Real.sqrt x) ^ p) (Set.Icc 0 R) :=
    ((Real.continuous_rpow_const (le_of_lt hp)).comp Real.continuous_sqrt).continuousOn
  let δ : ℝ := ε / (3 * ((n : ℝ) + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 R
    (fun x : ℝ => (Real.sqrt x) ^ p) hfp_cont δ hδ_pos
  have happrox : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      (∀ a b, ‖X a b - X₀ a b‖ < 1) →
      ‖(linDet_absPow X p) i j - (Polynomial.aeval (Xᴴ * X) P) i j‖ ≤ (n : ℝ) * δ := by
    intro X hX
    have hH : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
    let V : Matrix (Fin n) (Fin n) ℂ :=
      (hH.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    let lam : Fin n → ℝ := hH.isHermitian.eigenvalues
    have htr : ∑ k : Fin n, lam k = ∑ a : Fin n, ∑ b : Fin n, ‖X a b‖ ^ 2 := by
      have h1 : Complex.re (Matrix.trace (Xᴴ * X)) = ∑ k : Fin n, lam k := by
        rw [hH.isHermitian.trace_eq_sum_eigenvalues]
        simp [lam]
      have h2 : Complex.re (Matrix.trace (Xᴴ * X)) =
          ∑ a : Fin n, ∑ b : Fin n, ‖X a b‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hmul : star (X a b) * X a b = ((‖X a b‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul']; norm_cast
        rw [hmul, Complex.ofReal_re]
      linarith
    have hlam_mem : ∀ k : Fin n, lam k ∈ Set.Icc 0 R := by
      intro k
      refine ⟨hH.eigenvalues_nonneg k, ?_⟩
      have hle1 : lam k ≤ ∑ m : Fin n, lam m :=
        Finset.single_le_sum (fun m _ => hH.eigenvalues_nonneg m) (Finset.mem_univ k)
      have hle2 : ∑ a : Fin n, ∑ b : Fin n, ‖X a b‖ ^ 2 ≤ R0 := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have htri : ‖X a b‖ ≤ ‖X₀ a b‖ + 1 := by
          have h1 : ‖X a b‖ ≤ ‖X a b - X₀ a b‖ + ‖X₀ a b‖ := by
            simpa using norm_add_le (X a b - X₀ a b) (X₀ a b)
          linarith [hX a b]
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact le_trans (le_trans hle1 (by linarith)) (le_max_left R0 1)
    have hdiff : linDet_absPow X p - Polynomial.aeval (Xᴴ * X) P =
        V * Matrix.diagonal (fun k => (((Real.sqrt (lam k)) ^ p - P.eval (lam k) : ℝ) : ℂ)) * Vᴴ := by
      rw [← linDet_cfc_polynomial hH.isHermitian P]
      unfold linDet_absPow
      rw [hH.isHermitian.cfc_eq, hH.isHermitian.cfc_eq]
      simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose, Function.comp_def, V, lam]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext a b
      by_cases hab : a = b <;> simp [hab]
    have hentry : (linDet_absPow X p) i j - (Polynomial.aeval (Xᴴ * X) P) i j =
        ∑ k : Fin n, V i k * (((Real.sqrt (lam k)) ^ p - P.eval (lam k) : ℝ) : ℂ) * star (V j k) := by
      have h := congr_arg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hdiff
      change (linDet_absPow X p) i j - (Polynomial.aeval (Xᴴ * X) P) i j = _ at h
      rw [h, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [hentry]
    calc ‖∑ k : Fin n, V i k * (((Real.sqrt (lam k)) ^ p - P.eval (lam k) : ℝ) : ℂ) * star (V j k)‖
        ≤ ∑ k : Fin n, ‖V i k * (((Real.sqrt (lam k)) ^ p - P.eval (lam k) : ℝ) : ℂ) * star (V j k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hVi : ‖V i k‖ ≤ 1 :=
            entry_norm_bound_of_unitary hH.isHermitian.eigenvectorUnitary.2 i k
          have hVj : ‖star (V j k)‖ ≤ 1 := by
            rw [norm_star]
            exact entry_norm_bound_of_unitary hH.isHermitian.eigenvectorUnitary.2 j k
          have hPk : ‖(((Real.sqrt (lam k)) ^ p - P.eval (lam k) : ℝ) : ℂ)‖ ≤ δ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
            exact le_of_lt (hP (lam k) (hlam_mem k))
          calc ‖V i k * (((Real.sqrt (lam k)) ^ p - P.eval (lam k) : ℝ) : ℂ) * star (V j k)‖
              = ‖V i k‖ * ‖(((Real.sqrt (lam k)) ^ p - P.eval (lam k) : ℝ) : ℂ)‖ * ‖star (V j k)‖ := by
                rw [norm_mul, norm_mul]
            _ ≤ 1 * δ * 1 := by gcongr
            _ = δ := by ring
      _ = (n : ℝ) * δ := by simp
  have hpoly_cont : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ =>
      (Polynomial.aeval (Xᴴ * X) P) i j) := by
    have h1 : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => Xᴴ * X) := by
      have hconj : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => Xᴴ) := by
        apply continuous_matrix
        intro a b
        exact Complex.continuous_conj.comp (continuous_apply_apply b a)
      exact hconj.mul continuous_id
    exact (continuous_apply_apply i j).comp ((linDet_continuous_aeval P).comp h1)
  have hev_ent : ∀ᶠ X in nhds X₀, ∀ a b : Fin n, ‖X a b - X₀ a b‖ < 1 := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    have hcont_ab : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => X a b) := continuous_apply_apply a b
    have ht := Metric.tendsto_nhds.mp ((hcont_ab.continuousAt (x := X₀)).tendsto) 1 zero_lt_one
    filter_upwards [ht] with X hX
    simpa [dist_eq_norm] using hX
  have hev_poly : ∀ᶠ X in nhds X₀,
      ‖(Polynomial.aeval (Xᴴ * X) P) i j - (Polynomial.aeval (X₀ᴴ * X₀) P) i j‖ < ε / 3 := by
    have ht := Metric.tendsto_nhds.mp (hpoly_cont.continuousAt (x := X₀)).tendsto (ε / 3) (by linarith)
    filter_upwards [ht] with X hX
    simpa [dist_eq_norm] using hX
  have hnδ : (n : ℝ) * δ < ε / 3 := by
    have hlt : (n : ℝ) < (n : ℝ) + 1 := by linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * (ε / (3 * ((n : ℝ) + 1)))
        = (ε / 3) * ((n : ℝ) / ((n : ℝ) + 1)) := by field_simp
      _ < (ε / 3) * 1 := by
          gcongr
          exact (div_lt_one hpos).mpr hlt
      _ = ε / 3 := mul_one _
  filter_upwards [hev_ent, hev_poly] with X hX_ent h3
  have hX0_ent : ∀ a b, ‖X₀ a b - X₀ a b‖ < 1 := by intro a b; simp
  have h1 := happrox X hX_ent
  have h2 := happrox X₀ hX0_ent
  rw [dist_eq_norm]
  calc ‖(linDet_absPow X p) i j - (linDet_absPow X₀ p) i j‖
      = ‖((linDet_absPow X p) i j - (Polynomial.aeval (Xᴴ * X) P) i j) +
          ((Polynomial.aeval (Xᴴ * X) P) i j - (Polynomial.aeval (X₀ᴴ * X₀) P) i j) -
          ((linDet_absPow X₀ p) i j - (Polynomial.aeval (X₀ᴴ * X₀) P) i j)‖ := by
        congr 1; ring
    _ ≤ ‖((linDet_absPow X p) i j - (Polynomial.aeval (Xᴴ * X) P) i j) +
          ((Polynomial.aeval (Xᴴ * X) P) i j - (Polynomial.aeval (X₀ᴴ * X₀) P) i j)‖ +
        ‖(linDet_absPow X₀ p) i j - (Polynomial.aeval (X₀ᴴ * X₀) P) i j‖ :=
        norm_sub_le _ _
    _ ≤ ‖(linDet_absPow X p) i j - (Polynomial.aeval (Xᴴ * X) P) i j‖ +
        ‖(Polynomial.aeval (Xᴴ * X) P) i j - (Polynomial.aeval (X₀ᴴ * X₀) P) i j‖ +
        ‖(linDet_absPow X₀ p) i j - (Polynomial.aeval (X₀ᴴ * X₀) P) i j‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma linDet_posSemidef_add_eps_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (M + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  have h1 : ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
    have hdiag : ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        Matrix.diagonal (fun _ : Fin n => (t : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro _; exact RCLike.ofReal_pos.mpr ht
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM.isHermitian.add h1.isHermitian, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hM.dotProduct_mulVec_nonneg x) (h1.dotProduct_mulVec_pos hx)

theorem wishpool_solution : wishpool_target_prop := by
  intro n _hn A B hA hB p hp
  rw [linDet_absPow_eq_target (B * A) hp, linDet_absPow_eq_target (A * B) hp]
  let fL : ℝ → ℝ := fun t =>
    Complex.re (Matrix.det ((A + (t : ℂ) • 1) ^ 2 +
      linDet_absPow ((B + (t : ℂ) • 1) * (A + (t : ℂ) • 1)) p))
  let fR : ℝ → ℝ := fun t =>
    Complex.re (Matrix.det ((A + (t : ℂ) • 1) ^ 2 +
      linDet_absPow ((A + (t : ℂ) • 1) * (B + (t : ℂ) • 1)) p))
  have hAt : Continuous (fun t : ℝ => A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hBt : Continuous (fun t : ℝ => B + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hfL : Continuous fL :=
    Complex.continuous_re.comp
      (((hAt.pow 2).add ((linDet_continuous_absPow hp).comp (hBt.mul hAt))).matrix_det)
  have hfR : Continuous fR :=
    Complex.continuous_re.comp
      (((hAt.pow 2).add ((linDet_continuous_absPow hp).comp (hAt.mul hBt))).matrix_det)
  have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), fL t ≤ fR t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact linDet_posDef_case (linDet_posSemidef_add_eps_one hA ht)
      (linDet_posSemidef_add_eps_one hB ht) hp
  have hlim : fL 0 ≤ fR 0 :=
    le_of_tendsto_of_tendsto (hfL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hfR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hle
  simpa [fL, fR] using hlim
