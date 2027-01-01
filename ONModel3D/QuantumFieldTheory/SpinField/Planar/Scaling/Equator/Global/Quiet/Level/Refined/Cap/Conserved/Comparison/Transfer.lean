module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Rescale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exchange the two positions of the common ring profile. Both
readings use the same external packet and radial mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space Eigen Band Lowest BoundedOrbit flow)
open Stress.Multiple.Expansion.Window
open Stress.Visible.Spin (Family)
open scoped Topology InnerProductSpace

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {K : Kernel 2} {μ : FieldLaw 2} {Δ p d : ℝ}
    {A : Table ι} {B : Table κ} {C : Table τ} {r : Spacing}
    {x y : Point 2}
local notation "G₀" => magneticExtension K
variable {u v : Space (magneticExtension K) Δ}

open Stress.Multiple.Expansion.Window.Table (ringRegion finite transfer_sum)

variable {σ : Type} [Fintype σ] {a : σ → Point 2 → ℝ}

theorem active {T : σ → Table ι} {w : σ → Space G₀ Δ} {Z : ℝ}
    (hl : MagneticLaw μ K Δ) (hd : 3 ≤ d) (hp : 2*d+3 < p)
    (ha : ∀ i, Packet (T i) G₀ Δ p 3 (w i)) (hb : B.valid)
    (hc : Packet C G₀ Δ p d v)
    (hα : ∀ i, Continuous (a i)) (hs : ∀ i, tsupport (a i) ⊆ ringRegion)
    (h : Tendsto (fun r => ∫ x, ∑ i, factor d r * finite G₀ Δ r (w i) B C x 0 * a i x)
      atBot (𝓝 Z)) :
    Tendsto (fun r => ∫ x, ∑ i, common G₀ Δ d r (T i) B v x * a i x) atBot (𝓝 Z) := by
  refine transfer_sum (P := fun i r x => factor d r * finite G₀ Δ r (w i) B C x 0)
    (Q := fun i r x => common G₀ Δ d r (T i) B v x) (α := a) ?_
    (fun i _ hr => common_integrable hl (ha i).valid hb hr (hα i) (hs i) d v) ?_ h
  · intro i r hr
    refine ((Table.finite_integrable hl hb hc.valid hr (hα i) (hs i) (w i)).const_mul
      (factor d r)).congr (.of_forall fun x => ?_)
    dsimp only
    ring
  intro i
  exact integrated (U := fun r x => scale d r * Table.slice G₀ Δ r (T i) B v x)
    (V := fun r x => finite G₀ Δ r (w i) B C x 0) hp (hα i) (hs i)
    fun hr _ hx => left hl (by linarith only [hp,hd]) (ha i) hb hc hr hx

theorem passive {T : σ → Table κ} {w : σ → Space G₀ Δ}
    (hl : MagneticLaw μ K Δ) (hd : 3 ≤ d) (hp : 2*d+3 < p) (ha : A.valid)
    (hb : ∀ i, Packet (T i) G₀ Δ p d (w i)) (hc : Packet C G₀ Δ p d v) (hv : Lowest v)
    (hα : ∀ i, Continuous (a i)) (hs : ∀ i, tsupport (a i) ⊆ ringRegion)
    (h : ∀ {r : Spacing}, r.val ≤ 1/32 →
      (∫ x, ∑ i, finite G₀ Δ r (w i) A C (-x) 0 * a i x) = 0) :
    Tendsto (fun r => ∫ x, ∑ i, common G₀ Δ d r A (T i) v x * a i x) atBot (𝓝 0) := by
  refine transfer_sum (P := fun i r x => factor d r *
    (scale d (width enlarge r) * finite G₀ Δ r (w i) A C (-x) 0))
    (Q := fun i r x => common G₀ Δ d r A (T i) v x) (α := a) ?_
    (fun i _ hr => common_integrable hl ha (hb i).valid hr (hα i) (hs i) d v) ?_ ?_
  · intro i r hr
    refine ((Table.finite_neg_integrable hl ha hc.valid hr (hα i) (hs i) (w i)).const_mul
      (factor d r * scale d (width enlarge r))).congr (.of_forall fun x => ?_)
    dsimp only
    ring
  · intro i
    exact integrated (U := fun r x => scale d r * Table.slice G₀ Δ r A (T i) v x)
      (V := fun r x => scale d (width enlarge r) * finite G₀ Δ r (w i) A C (-x) 0)
      hp (hα i) (hs i) fun hr _ hx =>
        right hl (by linarith only [hp,hd]) ha (hb i) hc hv hr hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (⟨1/32,by norm_num⟩ : Spacing)] with r hr
  simp only [mul_assoc,← Finset.mul_sum,integral_const_mul,h hr,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
