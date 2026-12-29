module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Decouple.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Decouple.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Small covariances of bounded tests give small information

At a fixed separation the joint density has a bounded higher moment and a
finite approximation with a number of letters independent of the scale. The
covariances of the letters control total variation and then information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Cell (information information_le information_eq measurable_local)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem read_measurable (A : Finset Site) :
    Measurable[information (A : Set Site)] (read (N := 2) A) :=
  measurable_local (continuous_read A).measurable fun _ _ h => funext fun x => h x.val x.property

theorem information_depends {A : Set Site} {f : SpinConfiguration 2 → ℝ}
    (h : Measurable[information A] f) : DependsOn f A :=
  CenterPlane.dependsOn_of_observed (information_eq A ▸ h)

/-- The bound at one scale, for any joint density of the two readings. -/
theorem decouples_at (hν : IsFreeBoundaryState betaChi ν) {P Q : Finset Site} (hd : Disjoint P Q)
    {K : SpinConfiguration 2 × SpinConfiguration 2 → ℝ} {C η δ r : ℝ} {N : ℕ}
    (h : Recovery.Block.Compact.Joint ν.toMeasure (information (Q : Set Site))
      (information (P : Set Site)) K)
    (hm : Recovery.Block.Compact.Moment ν.toMeasure K C)
    (ha : Recovery.Block.Compact.Approx ν.toMeasure (information (P : Set Site)) K N η)
    (hr : 1 ≤ r) (hw : Weak ν P Q δ) :
    Stress.Fixed.Construction.Displacement.Report.Layer.cmi ν ∅ P Q ≤
      r^4 * (2*η + N*(2*δ)) + 4/r * C := by
  have hi := (Recovery.Layer.pair_info hν hd.symm).2
  rw [Recovery.Layer.pair_fst,Recovery.Layer.pair_snd] at hi
  rw [← hi]
  refine (Decouple.information_bound h (information_le _) (information_le _)
    (read_measurable Q) (read_measurable P) hm hr).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  refine Decouple.total h (information_le _) (information_le _) ha fun φ ψ hφ hψ hφ' hψ' => ?_
  have ht := hw ψ φ (hψ.mono (information_le _) le_rfl) (hφ.mono (information_le _) le_rfl)
    (information_depends hψ) (information_depends hφ) hψ' hφ'
  rwa [mul_comm (∫ σ, ψ σ ∂ν.toMeasure),integral_congr_ae
    (.of_forall fun σ => mul_comm (ψ σ) (φ σ))] at ht

theorem decouples (hν : IsFreeBoundaryState betaChi ν) : Decouples ν := by
  intro κ s ε hs hε
  let M : ℕ := ⌈24 * |κ|/s⌉₊
  have hM : 24 * |κ| ≤ M*s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  obtain ⟨C,hC,hu⟩ := Recovery.Block.Compact.uniform hν Current.bounded_twist M
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let R := 1 + 8*C/ε
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRC : 4/R*C ≤ ε/2 := by
    have he : ε*R = ε + 8*C := by
      unfold R
      field_simp
    rw [div_mul_eq_mul_div,div_le_iff₀ hR₀]
    linarith only [he,hε]
  let η := ε/(8*R^4)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := hu η hη
  let δ := ε/(8*R^4*(N+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : R^4*(2*η) = ε/4 := by
    unfold η
    field_simp
    ring
  have h₂ : R^4*(((N:ℝ)+1)*(2*δ)) = ε/4 := by
    unfold δ
    field_simp
    ring
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (24/s)] with r hr
  intro P Q hP hQ hw
  have hr' : 24 ≤ s*r := by
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp hr
  have hr₀ : 0 < r := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hr') hs.le
  let n := ⌊s*r/12⌋₊
  have hn₁ : (n:ℝ) ≤ s*r/12 := Nat.floor_le (by positivity)
  have hn₂ : s*r/12 < n+1 := Nat.lt_floor_add_one _
  have hn : 1 ≤ n := Nat.le_floor (by push_cast; linarith only [hr'])
  have hbox : (P : Set Site) ⊆ (box (M*n) : Set Site) := by
    intro x hx
    refine Critical.mem_box_norm.mpr ((hP x hx).trans ?_)
    push_cast
    have ha : κ*r ≤ |κ| * r := mul_le_mul_of_nonneg_right (le_abs_self κ) hr₀.le
    have hb : 24 * |κ| * r ≤ M*s*r := mul_le_mul_of_nonneg_right hM hr₀.le
    have hc : (M:ℝ)*(s*r/24) ≤ M*n :=
      mul_le_mul_of_nonneg_left (by linarith only [hn₂,hr']) (Nat.cast_nonneg M)
    linarith only [ha,hb,hc]
  have hdist : ∀ x ∈ (Q : Set Site), ∀ y ∈ (P : Set Site), 12*(n:ℝ) ≤ ‖x-y‖ := by
    intro x hx y hy
    rw [norm_sub_rev]
    linarith only [hQ y hy x hx,hn₁]
  have hdis : Disjoint P Q := Finset.disjoint_left.mpr fun x hx hx' => by
    have h := hQ x hx x hx'
    rw [sub_self,norm_zero] at h
    linarith only [h,hr']
  obtain ⟨⟨K,hK⟩,hall⟩ := hN n hn (Q : Set Site) (P : Set Site) (.inr hbox) hdist
  obtain ⟨hm,ha⟩ := hall K hK
  refine (decouples_at hν hdis hK hm ha hR hw).trans ?_
  have hl : R^4*((N:ℝ)*(2*δ)) ≤ R^4*(((N:ℝ)+1)*(2*δ)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    linarith only
  linarith only [h₁,h₂,hl,hRC,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
