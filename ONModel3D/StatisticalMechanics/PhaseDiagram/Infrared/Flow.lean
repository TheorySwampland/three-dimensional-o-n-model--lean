module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Twist
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Generator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation

/-! Local rotations of a Gibbs configuration. The score is the negative
first variation of the exchange energy, without its factor of inverse
temperature. Its derivative gives the bond form in the Ward identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+}

def flow (B : Generator N) (a : Site →₀ ℝ) (t : ℝ) : SpinConfiguration N → SpinConfiguration N :=
  twist fun x => B.rotation (t * a x)

theorem flow_apply (B : Generator N) (a : Site →₀ ℝ) (t : ℝ) (σ : SpinConfiguration N)
    (x : Site) : (flow B a t σ x).val = B.rotation (t * a x) (σ x).val := rfl

theorem flow_zero (B : Generator N) (a : Site →₀ ℝ) (σ : SpinConfiguration N) :
    flow B a 0 σ = σ := by
  funext x
  apply Subtype.ext
  rw [flow_apply,zero_mul,B.rotation_zero_apply]

theorem continuous_flow (B : Generator N) (a : Site →₀ ℝ) :
    Continuous (Function.uncurry (flow B a)) := by
  apply continuous_pi
  intro x
  apply continuous_induced_rng.mpr
  exact B.continuous_rotation.comp ((continuous_fst.mul continuous_const).prodMk
    ((continuous_spin N x).comp continuous_snd))

theorem hasDerivAt_flow (B : Generator N) (a : Site →₀ ℝ) (t : ℝ)
    (σ : SpinConfiguration N) (x : Site) :
    HasDerivAt (fun r => (flow B a r σ x).val)
      (a x • B.op (flow B a t σ x).val) t := by
  have h := (B.hasDerivAt_rotation (t * a x) (σ x).val).scomp t
    ((hasDerivAt_id' t).mul_const (a x))
  simpa only [Function.comp_def,one_mul,flow_apply] using h

def difference (a : Site →₀ ℝ) (e : LatticeBond) : ℝ := a e.1 - a (target e)

def exchange (N : ℕ+) (a : Site →₀ ℝ) : C(SpinConfiguration N,ℝ) :=
  Pressure.energy N (incidentBonds a.support)

def score (B : Generator N) (a : Site →₀ ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ e ∈ incidentBonds a.support, difference a e * ⟪(σ e.1).val,B.op (σ (target e)).val⟫_ℝ

def response (B : Generator N) (a : Site →₀ ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ e ∈ incidentBonds a.support, difference a e ^ 2 *
    ⟪B.op (σ e.1).val,B.op (σ (target e)).val⟫_ℝ

def stiffness (a : Site →₀ ℝ) : ℝ :=
  ∑ e ∈ incidentBonds a.support, difference a e ^ 2

theorem continuous_score (B : Generator N) (a : Site →₀ ℝ) : Continuous (score B a) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_spin N e.1).inner (𝕜 := ℝ) (B.op.continuous.comp (continuous_spin N (target e))))

theorem continuous_response (B : Generator N) (a : Site →₀ ℝ) : Continuous (response B a) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    ((B.op.continuous.comp (continuous_spin N e.1)).inner (𝕜 := ℝ)
      (B.op.continuous.comp (continuous_spin N (target e))))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
