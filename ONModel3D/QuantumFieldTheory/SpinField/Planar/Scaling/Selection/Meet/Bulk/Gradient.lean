module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Zero

/-! The infinite gradient of a weighted insertion is an actual
continuous linear map given by local changes. Its vanishing follows
from zero posterior covariance density for the projected inserts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Fisher Erase Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {q : Letters A} {b : ℕ} {K : Channel b A}
    (Q : Sample B q) (a d : A) (hp : Homogeneous q) (hk : K.push q = q)
    {m : ℕ} (hm : 3 ≤ m) (hw : Q.LayerNorm cubes (Orbit.weight m))

include hp hk hm hw in
theorem exists_gradient :
    ∃ G : E →L[ℝ] Hilbert q, ∀ f, Tendsto (trunc Q a d f) atTop (𝓝 (G f)) := by
  obtain ⟨κ,hκ,_,hl⟩ := floor K
  choose g hg using fun f =>
    cauchySeq_tendsto_of_complete (cauchy Q a d f hp hk hκ hl hm hw)
  let L : E →ₗ[ℝ] Hilbert q :=
    { toFun := g
      map_add' x y := tendsto_nhds_unique (hg (x+y))
        (((hg x).add (hg y)).congr fun n => (trunc_add Q a d x y n).symm)
      map_smul' c x := tendsto_nhds_unique (hg (c • x))
        (((hg x).const_smul c).congr fun n => (trunc_smul Q a d x c n).symm) }
  have hb (f : E) : ‖L f‖ ≤ factor κ * ‖f‖ :=
    le_of_tendsto (hg f).norm (Eventually.of_forall (uniform_norm Q a d f hp hk hκ hl hm hw))
  exact ⟨L.mkContinuous (factor κ) hb,hg⟩

def gradient := (exists_gradient Q a d hp hk hm hw).choose

theorem convergence (f : E) :
    Tendsto (trunc Q a d f) atTop (𝓝 (gradient Q a d hp hk hm hw f)) :=
  (exists_gradient Q a d hp hk hm hw).choose_spec f

theorem gradient_bound {κ : ℝ} (hκ : 0 < κ) (hl : Floor K κ) :
    ‖gradient Q a d hp hk hm hw‖ ≤ factor κ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (factor_nonneg κ)
  intro f
  exact le_of_tendsto (convergence Q a d hp hk hm hw f).norm
    (Eventually.of_forall (uniform_norm Q a d f hp hk hκ hl hm hw))

def projected (f : E) (n : ℕ) := cube Q hk (n := n) (localRead Q f (n+1))

theorem zero_of_projected (h : Private K) (f : E)
    (hz : Tendsto (projected Q hk f) atTop (𝓝 0)) :
    gradient Q a d hp hk hm hw f = 0 := by
  let F : ∀ n, (↥(box n) → A) → ℝ := fun n => localRead Q f (n+1)
  have hv := (convergence Q a d hp hk hm hw f).comp (tendsto_add_atTop_nat 1)
  refine eliminate Q hk a d F h hp ?_ hz
  exact hv.congr fun n => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
