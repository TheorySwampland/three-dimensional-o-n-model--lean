module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Result

/-! The centered terminal and central scores of the observed first layer,
and the small-count part of the drift deviation in `centerstep/drift.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open MeasureTheory Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

def radius (p : Profile N V E) (i : Side E) := p.2 (i,true)

theorem continuous_radius : Continuous (radius (N := N) (V := V) (E := E)) :=
  continuous_pi fun _ => (continuous_apply _).comp continuous_snd

theorem amp_clear (p : Profile N V E) (j : Bool) :
    G.α (View.clear G p) j = G.α p j := by
  funext i
  simp only [Graph.α,View.clear,View.norm_pose]

theorem amp_record (s : ℝ) (ω : Snapshot N V E) (j : Bool) :
    G.α (View.record G s ω) j = G.amp ω.1 j := by
  rw [View.record, amp_clear]
  funext i
  simp only [Graph.α, Graph.profile, Graph.amp, Graph.drift, norm_mul, Complex.norm_conj]

theorem radius_record (s : ℝ) (ω : Snapshot N V E) :
    radius (View.record G s ω) = G.T ω.1 s ω.2 true := rfl

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def signal (s : ℝ) (k : Bool) (ω : Snapshot N V E) (i : Side E) :=
  Shift.signal G.u G.v (G.α (View.record G s ω) true) s (G.T ω.1 s ω.2 true) k
    (fun a => View.phase G s ω (true,a)) i

def reading (s : ℝ) (k : Bool) (l : Profile N V E → Side E → ℝ) (ω : Snapshot N V E) :=
  ∑ i, l (View.record G s ω) i * signal G s k ω i

def U (a : E → ℝ) (s : ℝ) (ω : Snapshot N V E) :=
  Leaf.terminal G.u G.v (G.amp ω.1 true) a s (G.T ω.1 s ω.2 true)

def W (a : E → ℝ) (s : ℝ) (ω : Snapshot N V E) :=
  Leaf.central G.u G.v (G.amp ω.1 true) a s (G.T ω.1 s ω.2 true)

def short (a : E → ℝ) (b s : ℝ) (ω : Snapshot N V E) (i : Side E) :=
  if U G a s ω i ≤ b⁻¹ then Flow.deviation G a ω.1 s ω.2 i else 0

def cost (a : E → ℝ) (b s : ℝ) (ω : Snapshot N V E) (i : Side E) :=
  U G a s ω i * min (U G a s ω i) b⁻¹

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end
