module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Place

/-! Choose the outer reference first, then a single moment order and
the smaller walls. Both the ordinary and the remote estimates hold
uniformly over all separated lattice positions with these same choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open Filter PhaseDiagram Direction Determinant
open Synchronous (Reading E)
open QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Construction.Displacement (differences)
open Planar.Scaling.Thermal
open Heated.Rigid.Truncate (high)

variable {β : ℝ} {F : ℕ → Frame} {R d : ℕ → ℕ} {X : ℕ → Reading}

set_option maxHeartbeats 1000000 in
theorem of_legs (hν : Detect.Row β (XY.freeState β)) (hs : Scale β F R)
    (hx : Determinant.Shifted F R d X) (he : Drift β F R) (hp : Predictable β R X)
    (hleg : ∀ J : ℕ, 1 ≤ J → ∀ q : ℕ, 0 < q →
      ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ k : Fin 2, ∀ I : List (Fin 3), I.length ≤ 2 →
        high β q (differences I (spin (F i).a k)) (R i/J) ≤ C / (R i:ℝ)^I.length) :
    Regular.Step β F R := by
  refine ⟨_,_,_,_,represents hs hx,?_⟩
  intro B J _ hJ
  obtain ⟨M,hM,p,C,hp',hc,hm⟩ := ((eventually_ge_atTop (B+6)).and he.bound).exists
  obtain ⟨L,hL,A,ha⟩ := ((eventually_ge_atTop (2*J)).and (hp (4*p) (by omega))).exists
  have hL' : 1 ≤ L := by omega
  obtain ⟨D,_,hd⟩ := hleg L hL' (4*p) (by omega)
  obtain ⟨n,K,_,h⟩ := Moment.compare
  have hK := h hν
  have hP : 1 ≤ p := by omega
  let Z := max 1 (max A D)
  have hz := one_le_mul_of_one_le_of_one_le hK.cost (show 1 ≤ Z from le_max_left ..)
  have hc' : 1 ≤ max 1 C := le_max_left ..
  refine ⟨total (max 1 C) (K*Z),total_nonneg (zero_le_one.trans hc') hz,?_⟩
  filter_upwards [hm,he.outside M,ha,hd,hx.support,Shifted.room hx hs.grow hL',
    (Grid.radius_grows hs.grow hL').eventually_ge_atTop (max n 3)] with i hi hy h₁ h₂ hv hsmall h₃
  obtain ⟨Λ,hΛ,hb,hδ⟩ := hi
  have hr : R i / L ≤ R i := Nat.div_le_self _ _
  have hR : 1 ≤ R i := by omega
  let T := box ((B+5)*R i)
  have hT : neighborhood T ⊆ box (M*R i) := outer hR hM
  have hu : Reference β T (XY.freeLaw β Λ) :=
    .inr ⟨Λ,(subset_neighborhood T).trans (hT.trans hΛ),rfl⟩
  have hu' : Reference β T (XY.freeState β) := .inl rfl
  have prepare {ν : Law} (hν' : Reference β T ν) :
      Window β T ν p (R i) (R i/L) (B*R i) (K*Z) (F i).a (X i) :=
    Window.of_costs hν hν' hK (by omega) (by omega) hr hP hv hsmall h₁ h₂
  have mo := Motion.ordinary (R := R i) hν.pos.le T hP hc'
  have mr := Motion.remote hT hy hc hb hδ
  intro x hX z hZ hXZ
  have hg := separation hJ hL hXZ
  refine ⟨(prepare hu').pair mo hX hZ hg,(prepare hu).pair mr hX hZ hg,?_⟩
  intro y hY hYX hYZ
  have hg₁ := separation hJ hL hYX
  have hg₂ := separation hJ hL hYZ
  exact ⟨(prepare hu').triple mo hX hZ hg hY hg₁ hg₂,
    (prepare hu).triple mr hX hZ hg hY hg₁ hg₂⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
end
