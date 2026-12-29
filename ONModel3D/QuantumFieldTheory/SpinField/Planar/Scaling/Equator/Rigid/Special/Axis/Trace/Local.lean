module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Frame
import Mathlib.Topology.MetricSpace.Thickening

/-! Locality for spacetime translates of a single spatial approximate
identity at time zero implies locality of every compact real test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open MeasureTheory Filter Margin Vacuum Set
open Critical.Rotation (EnergyPoint Plane)
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open Turn (Event)

def bump (n : ℕ) (y : Plane) (x : Plane) : ℝ := spatialWindow n (x-y)

theorem buffer {U : Region} (ho : IsOpen U) {f : Event → ℝ} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ location 0 ⁻¹' U) :
    ∀ᶠ n in atTop, ∀ p ∈ tsupport f, ∀ x ∈ tsupport (bump n p.2),
      location 0 (p.1,x) ∈ U := by
  have hh : Continuous (location 0) := by
    unfold location ofSpaceTime
    fun_prop
  obtain ⟨ε,hε,he⟩ := hc.isCompact.exists_thickening_subset_open (ho.preimage hh) hs
  filter_upwards [spatialWindow_shrinks ε hε] with n hn p hp x hx
  have hx' : x - p.2 ∈ tsupport (spatialWindow n) := by
    change x ∈ tsupport (spatialWindow n ∘ Homeomorph.subRight p.2) at hx
    rw [tsupport_comp_eq_preimage] at hx
    exact hx
  apply he
  refine Metric.mem_thickening_iff.mpr ⟨p,hp,?_⟩
  rw [Prod.dist_eq,dist_self,max_lt_iff]
  exact ⟨hε,by rw [dist_eq_norm]; simpa only [Metric.mem_ball,dist_zero_right] using hn hx'⟩

variable {σ : Measure EnergyPoint} {X : ℕ → Lp ℂ 2 σ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E}

theorem inNet [SigmaFinite σ] (hX : ∀ n, ⇑(X n) =ᵐ[σ] spatialFactor n)
    (hl : ∀ U : Region, IsOpen U → ∀ n (p : Event),
      (∀ x ∈ tsupport (bump n p.2), location 0 (p.1,x) ∈ U) →
      V (shift p (X n)) ∈ network G U) : Crossing.InNet G V := by
  intro U ho f u hf hc hu hs
  refine local_of_translates V (hf.continuous.integrable_of_hasCompactSupport hc)
    hu hX ?_
  filter_upwards [buffer ho hc hs] with n hn p hp
  exact hl U ho n p (hn p hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
end
