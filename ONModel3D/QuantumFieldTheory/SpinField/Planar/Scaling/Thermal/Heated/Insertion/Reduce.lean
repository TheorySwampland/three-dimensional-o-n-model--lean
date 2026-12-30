module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Reach
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! The covariance of a bond with a separated magnetic word in a row is the
limit of the covariances in the compact tables, uniformly in the mesh, the
dose and the sites. The mean of the bond is the mean in the row. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Finset Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Exterior (spin)
open Exterior.Forest (Spaced pinnedSites)
open Reheat.Reconstruction (ends)
open Heat.Sign (coefficient)
open Dose (table OneArm)
open Dose.Prediction (Clear)
open Detect (Row)
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {k : ℕ}

theorem reduce (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ha : OneArm ν) {k₁ L δ : ℝ} {k₀ : ℕ} (hk : 0 < k₁)
    (hf : Dose.Transport.Flow ν k₀ k₁) (hL : 0 ≤ L) (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ᶠ R : ℕ in atTop, ∀ hR : 0 < R,
      ∀ t ∈ Set.Icc 0 L, ∀ (z : Fin 1 → LatticeBond) (w : Config 2 (k+k)),
        Spaced R δ (Fin.append z (pinnedSites R hR w)) →
        |tabled ν S p M R hR t z w - rowed ν S p R hR t z w| ≤ ε := by
  obtain ⟨C,D,hC,hD,hrow,htable,htr⟩ := truncates
  obtain ⟨a,C₁,ha₁,_,hC₁,hu⟩ := unit_ratio hν hp hb
  obtain ⟨N,l₀,n₀,hN,_,hbond⟩ := bond_reach hν hp hb hk hf hL (A := 1) one_pos
  let q := δ/20
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q ≤ 1 := by unfold q; linarith only [hδ']
  obtain ⟨A,hA,hspin⟩ := spin_factor hν hS hp ha hq hq₁
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let K := ∑ l : Fin (k+k) → Fin 2, |coefficient (ends k) l|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let G := 2 * (K * D * (C * (N * (C₁ * (1/q)^a))) * (C*A)^(k+k))
  have hG : 0 ≤ G := by unfold G; positivity
  have hsmall : Tendsto (fun M : ℕ => G * (2 / (((M+1)/4 : ℕ) : ℝ))^(1/2 : ℝ)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun M : ℕ => (M+1)/4) atTop atTop :=
      (Nat.tendsto_div_const_atTop (by norm_num : 4 ≠ 0)).comp (tendsto_add_atTop_nat 1)
    have h₂ := ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp h₁).rpow_const
      (p := (1/2 : ℝ)) (.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h₂
    simpa using! h₂.const_mul G
  filter_upwards [hsmall.eventually_le_const hε,eventually_ge_atTop 15] with M hM hM₁
  have hqR := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hq
  filter_upwards [eventual_row hν hp hb L,hspin,eventually_ge_atTop n₀,
    hqR.eventually_ge_atTop (max 1 l₀)] with R hrowR hspinR hRn hRq hR t ht z w hspace
  let m := (M+1)/4
  let r := ⌈q * (R:ℝ)⌉₊
  let b := temperature betaChi (Unit.T ν) R t
  let μ := Reheat.row (Unit.T ν) t R
  let τ := table ν (Unit.T ν) (M+1) R t
  have hμ : Row b μ := hrowR t ht
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hr₁ : q * R ≤ r := Nat.le_ceil _
  have hr₂ : (r:ℝ) ≤ q * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hq₀ : 1 ≤ q * R := (le_max_left _ _).trans hRq
  have hr₀ : 0 < r := Nat.cast_pos.mp (zero_lt_one.trans_le (hq₀.trans hr₁))
  have hrl : l₀ ≤ r := Nat.cast_le.mp (((le_max_right _ _).trans hRq).trans hr₁)
  have hqδ : δ * R = 20 * (q * R) := by unfold q; ring
  have hδR : δ * R ≤ R := mul_le_of_le_one_left hR'.le hδ'
  have hrR' : 4 * (r:ℝ) ≤ R := by linarith only [hr₂,hq₀,hqδ,hδR]
  have hrR : r ≤ R := by exact_mod_cast (by linarith only [hrR',hr₁,hq₀] : (r:ℝ) ≤ R)
  -- factors
  let zz (i : Fin (1+(k+k))) : Site := (Fin.append z (pinnedSites R hR w) i).1
  have hclear : Clear zz (fun _ => r) univ := by
    intro i _
    refine ⟨hr₀,fun j hij => ?_⟩
    have h := hspace.2 i j hij
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ h
    rw [hqδ]
    linarith only [hr₂,hq₀]
  have hin (i) : move (zz i) (box (4*r)) ⊆ box (2*R) := by
    intro x hx
    obtain ⟨u,hu',rfl⟩ := mem_map.mp hx
    refine mem_box_norm.mpr ((norm_add_le _ _).trans ((add_le_add
      (mem_box_norm.mp (hspace.1 i)) (mem_box_norm.mp hu')).trans ?_))
    push_cast
    linarith only [hrR']
  have hband : b ∈ Set.Icc 0 betaChi := ⟨hμ.pos.le,hμ.le⟩
  have hτ : Interior b (box (4*(m*R))) C τ := by
    refine (htable ν hν (Unit.T ν) (M+1) R t hband).mono (Critical.Cut.box_subset ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right R (Nat.mul_div_le (M+1) 4)
  have hm : 4 ≤ m := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have hmR : 2*(2*R) ≤ m*R := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right R hm
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  let e := (2 / (m:ℝ))^(1/2 : ℝ)
  have he : 0 ≤ e := by unfold e; positivity
  have heq : (((2*R:ℕ):ℝ) / (m*R:ℕ))^(1/2 : ℝ) = e := by
    unfold e
    congr 1
    push_cast
    field_simp
  let B := N * Unit.p ν r
  have hB : 0 < B := mul_pos hN (Unit.p_pos hν r)
  have hX : Factor b (centered μ (z 0).2) r B :=
    hbond R hRn t ht μ hμ (z 0).2 r hrl (by rw [one_mul]; exact Nat.cast_le.mpr hrR)
  have hY (c : Fin 2) : Factor b (spin ν S p R hR c) r A := hspinR hR b hband c r hr₁
  have hpair {I : Type} [Fintype I] [DecidableEq I] (y : I → Site)
      (F : I → Observable) (E : I → ℝ) (hy : Clear y (fun _ => r) univ)
      (hy' : ∀ i, move (y i) (box (4*r)) ⊆ box (2*R)) (hF : ∀ i, Factor b (F i) r (E i)) :
      |(∫ σ, ∏ i, F i (moveSpin (y i) σ) ∂τ.toMeasure) -
        ∫ σ, ∏ i, F i (moveSpin (y i) σ) ∂μ.toMeasure| ≤ D * (e * ∏ i, C * E i) := by
    have h := htr b μ hμ τ (2*R) (m*R) hτ (by omega) hmR y (fun _ => r) F E hy hy' hF
    rwa [heq] at h
  have hsub {I : Type} [Fintype I] (g : I → Fin (1+(k+k))) (hg : Function.Injective g) :
      Clear (zz ∘ g) (fun _ => r) univ := fun i _ =>
    ⟨hr₀,fun j hij => (hclear (g i) (mem_univ _)).2 (g j) (hg.ne hij)⟩
  have hz₀ : zz ∘ Fin.castAdd (k+k) = fun i => (z i).1 := funext fun i => by
    simp only [zz,Function.comp_apply,Fin.append_left]
  have hz₁ : zz ∘ Fin.natAdd 1 = fun j => (pinnedSites R hR w j).1 := funext fun j => by
    simp only [zz,Function.comp_apply,Fin.append_right]
  have hmark (σ) : mark μ z σ = ∏ i : Fin 1, centered μ (z 0).2 (moveSpin (z i).1 σ) := by
    rw [Fin.prod_univ_one]
    rfl
  -- the bond alone
  have h₁ : |∫ σ, mark μ z σ ∂τ.toMeasure| ≤ D * (e * (C*B)) := by
    have h := hpair (fun i : Fin 1 => (z i).1) (fun _ => centered μ (z 0).2) (fun _ => B)
      (hz₀ ▸ hsub _ (Fin.castAdd_injective 1 (k+k)))
      (fun i => by have := hin (i.castAdd (k+k)); rwa [show zz (i.castAdd (k+k)) = (z i).1 from
        congrFun hz₀ i] at this) (fun _ => hX)
    simp only [← hmark,Fin.prod_univ_one] at h
    have hz : ∫ σ, mark μ z σ ∂μ.toMeasure = 0 :=
      (hμ.integral_translate (z 0).1 (centered_continuous μ (z 0).2).measurable).trans
        (centered_mean μ (z 0).2)
    rwa [hz,sub_zero] at h
  -- one product of spins
  have h₂ (l) : |∫ σ, spins ν S p R hR w l σ ∂τ.toMeasure| ≤ (C*A)^(k+k) := by
    have h := hτ.bound (F := fun j => spin ν S p R hR (l j)) (hz₁ ▸ hsub _ (Fin.natAdd_injective (k+k) 1))
      (fun j => ((show move (pinnedSites R hR w j).1 (box (4*r)) ⊆ box (2*R) by
        have := hin (j.natAdd 1)
        rwa [show zz (j.natAdd 1) = (pinnedSites R hR w j).1 from congrFun hz₁ j] at this)).trans
          (Critical.Cut.box_subset (by omega)))
      (fun j => (hY (l j)).bounded) (fun j => (hY (l j)).depends)
    refine h.trans ((Finset.prod_le_prod₀ (fun j _ => mul_nonneg hC₀.le
      (Detect.prediction_nonneg _ _)) fun j _ => mul_le_mul_of_nonneg_left
        (hY (l j)).prediction hC₀.le).trans_eq ?_)
    simp
  -- the bond with one product of spins
  have h₃ (l) : |(∫ σ, mark μ z σ * spins ν S p R hR w l σ ∂τ.toMeasure) -
      ∫ σ, mark μ z σ * spins ν S p R hR w l σ ∂μ.toMeasure| ≤ D * (e * (C*B*(C*A)^(k+k))) := by
    let F : Fin (1+(k+k)) → Observable := Fin.append (fun _ => centered μ (z 0).2)
      fun j => spin ν S p R hR (l j)
    let E : Fin (1+(k+k)) → ℝ := Fin.append (fun _ => B) fun _ => A
    have h := hpair zz F E hclear hin fun i => by
      induction i using Fin.addCases with
      | left i => simp only [F,E,Fin.append_left]; exact hX
      | right i => simp only [F,E,Fin.append_right]; exact hY (l i)
    have hp (σ) : ∏ i, F i (moveSpin (zz i) σ) = mark μ z σ * spins ν S p R hR w l σ := by
      rw [Fin.prod_univ_add,hmark]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp only [F,Fin.append_left]
        rw [show zz (i.castAdd (k+k)) = (z i).1 from congrFun hz₀ i]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [F,Fin.append_right]
      rw [show zz (j.natAdd 1) = (pinnedSites R hR w j).1 from congrFun hz₁ j]
    have hE : ∏ i, C * E i = C*B*(C*A)^(k+k) := by
      rw [Fin.prod_univ_add]
      simp [E,Fin.append_left,Fin.append_right]
    simp only [hp,hE] at h
    exact h
  -- the word
  let F := Exterior.insertion ν S p R hR w
  have hFs (l) := spins_continuous (ν := ν) (S := S) (p := p) R hR w l
  have hexp : F = fun σ => ∑ l, coefficient (ends k) l * spins ν S p R hR w l σ :=
    funext (insertion_expand R hR w)
  have hexp' : (fun σ => mark μ z σ * F σ) = fun σ => ∑ l, coefficient (ends k) l *
      (mark μ z σ * spins ν S p R hR w l σ) := by
    funext σ
    rw [hexp,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  have hprod (ρ : State) : ∫ σ, mark μ z σ * F σ ∂ρ.toMeasure = ∑ l, coefficient (ends k) l *
      ∫ σ, mark μ z σ * spins ν S p R hR w l σ ∂ρ.toMeasure := by
    rw [hexp']
    exact word_integral ρ _ (fun l => (mark_continuous μ z).mul (hFs l)) _
  have h₄ : |∫ σ, F σ ∂τ.toMeasure| ≤ K * (C*A)^(k+k) := by
    rw [hexp,word_integral τ _ hFs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h₂ l) (abs_nonneg _)
  have h₅ : |(∫ σ, mark μ z σ * F σ ∂τ.toMeasure) - ∫ σ, mark μ z σ * F σ ∂μ.toMeasure| ≤
      K * (D * (e * (C*B*(C*A)^(k+k)))) := by
    rw [hprod,hprod,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (h₃ l) (abs_nonneg _)
  have hzin : (z 0).1 ∈ box ((M+1)*R) := by
    have h := hspace.1 (Fin.castAdd (k+k) 0)
    rw [Fin.append_left] at h
    exact Critical.Cut.box_subset (Nat.le_mul_of_pos_left _ (Nat.succ_pos M)) h
  have hP := Unit.p_pos hν R
  rw [tabled_eq hν μ M R hR t z hzin w]
  change |-(Unit.p ν R)⁻¹ * ((∫ σ, mark μ z σ * F σ ∂τ.toMeasure) -
    (∫ σ, mark μ z σ ∂τ.toMeasure) * ∫ σ, F σ ∂τ.toMeasure) -
      -(Unit.p ν R)⁻¹ * ∫ σ, mark μ z σ * F σ ∂μ.toMeasure| ≤ ε
  have hBp : B ≤ N * (C₁ * (1/q)^a) * Unit.p ν R := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hu r R hr₀ hrR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith only [ha₁]))
        (by linarith only [hC₁])) hP.le)) hN.le
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hr₀) hq]
    linarith only [hr₁]
  have hmul := mul_le_mul h₁ h₄ (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hmul
  have htotal : |(∫ σ, mark μ z σ * F σ ∂τ.toMeasure) -
      (∫ σ, mark μ z σ ∂τ.toMeasure) * (∫ σ, F σ ∂τ.toMeasure) -
        ∫ σ, mark μ z σ * F σ ∂μ.toMeasure| ≤ 2 * (K * D * (C*B) * (C*A)^(k+k)) * e := by
    have h := (abs_sub _ _).trans (add_le_add h₅ hmul)
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · congr 1; ring
    ring
  rw [← mul_sub,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hP),inv_mul_le_iff₀ hP]
  refine htotal.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBp hC₀.le)
      (by positivity)) (by positivity)) zero_le_two) he).trans ?_)
  calc
    _ = Unit.p ν R * (G * e) := by unfold G; ring
    _ ≤ Unit.p ν R * ε := mul_le_mul_of_nonneg_left hM hP.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
