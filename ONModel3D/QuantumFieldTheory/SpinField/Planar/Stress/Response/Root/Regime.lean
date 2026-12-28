module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.PairTail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Margin

/-! The common scale hypotheses for a vanishing physical report spacing.
They hold for the prescribed schedule and for the order of limits
in which the lattice spacing vanishes first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology


variable {l : Filter (ℝ × ℕ)} {A : ℝ} {f : ℕ → ℝ}

structure Regime (l : Filter (ℝ × ℕ)) : Prop where
  physical : Tendsto Prod.fst l (𝓝[>] (0 : ℝ))
  lattice : Tendsto Prod.snd l atTop
  spread : Tendsto (fun t => (t.2:ℝ) * t.1) l atTop

theorem regime_along (hf : Tendsto f atTop (𝓝[>] (0:ℝ)))
    (ht : Tendsto (fun n : ℕ => (n:ℝ)*f n) atTop atTop) : Regime (along f) := by
  constructor
  · exact tendsto_map'_iff.mpr hf
  · exact tendsto_map'_iff.mpr tendsto_id
  · exact tendsto_map'_iff.mpr ht

theorem regime_successive : Regime successive := by
  constructor
  · apply tendsto_def.mpr
    intro s hs
    rw [successive, mem_curry_iff]
    filter_upwards [hs] with x hx
    exact .of_forall fun _ => hx
  · apply tendsto_def.mpr
    intro s hs
    rw [successive, mem_curry_iff]
    exact .of_forall fun _ => hs
  · apply tendsto_atTop.2
    intro L
    rw [successive, eventually_curry_iff]
    filter_upwards [Coarse.positive] with h hh
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hh).eventually_ge_atTop L

theorem Regime.ready (s : Regime l) (hA : 0 ≤ A) {u : Test} (R : Local.Region u) :
    ∀ᶠ t in l, Ready R t.2 A t.1 := by
  have hs := (Coarse.width_tends A).const_mul 2
  rw [mul_zero] at hs
  filter_upwards [s.physical.eventually Coarse.positive,
    s.physical.eventually (Coarse.depth_large hA),
    s.physical.eventually (hs.eventually_le_const (by norm_num : (0:ℝ) < 1/4)),
    s.lattice.eventually (eventually_gt_atTop 0), s.spread.eventually_ge_atTop 4,
    s.physical.eventually (ready_small R A)] with t hh hd hb hn ht hr
  exact hr t.2 ⟨hn, hh, ht, hd, hb⟩

/-- Use the same grid at both coordinates of the common two-grid law.
Only the first coordinate is observed. -/
def design (k : ℕ) (D A h : ℝ) (n : ℕ)
    (hk : 4 ≤ (k:ℝ)) (hℓ : 4 * (k:ℝ) ≤ n * h) (hM : 1 ≤ depth A h) : Mesh.Root.Nets where
  k := k
  hk := hk
  D := D
  length := fun _ => n*h
  wide := fun _ => hℓ
  width := n * h * depth A h
  covers := fun _ => le_mul_of_one_le_right (by linarith) hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
