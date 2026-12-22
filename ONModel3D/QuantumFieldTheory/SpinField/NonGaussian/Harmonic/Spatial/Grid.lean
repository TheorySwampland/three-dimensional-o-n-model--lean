module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Use the same sampling cells as the critical spin field. Lifts may depend on the whole sample and need only converge in physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {ι : Type} {f : Filter α}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : α → ℕ} {X Y : ι → Point 2}
    {x y z : α → ι → Site} {s t δ C η : ℝ} {i : ι} {j k : Fin 3}

def unit (v : ℕ) := ((2:ℝ)^v)⁻¹
def point (v : ℕ) (x : Site) := latticePoint (unit v) x
def index (v : ℕ) := translationSite (unit v)

theorem unit_pos (v : ℕ) : 0 < unit v := by unfold unit; positivity

theorem unit_zero (hv : Tendsto v f atTop) : Tendsto (fun a => unit (v a)) f (𝓝 0) :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hv).inv_tendsto_atTop

theorem point_apply (v : ℕ) (x : Site) (j : Fin 3) :
    point v x j = (x j:ℝ)/(2:ℝ)^v := by rw [point,latticePoint,unit,div_eq_inv_mul]

theorem point_add (v : ℕ) (u w : Site) : point v (u+w) = point v u + point v w := by
  funext j
  simp only [Pi.add_apply,point_apply,Int.cast_add,add_div]

theorem point_sub (v : ℕ) (u w : Site) : point v (u-w) = point v u - point v w := by
  funext j
  simp only [Pi.sub_apply,point_apply,Int.cast_sub,sub_div]

theorem point_dist (v : ℕ) (u w : Site) : dist (point v u) (point v w) = dist u w/(2:ℝ)^v := by
  rw [dist_eq_norm,← point_sub,point,dist_eq_norm,div_eq_inv_mul]
  exact Critical.norm_sample_site (⟨_,unit_pos v⟩) _

theorem grid_limit {u : α → Point 2} {w : Point 2} (hv : Tendsto v f atTop)
    (hu : Tendsto u f (𝓝 w)) : Tendsto (fun a => point (v a) (index (v a) (u a))) f (𝓝 w) := by
  have hh : Tendsto (fun a => point (v a) (index (v a) (u a)) - u a) f (𝓝 0) :=
    squeeze_zero_norm (fun a => norm_latticePoint_translationSite_sub_le (unit_pos _) _) (unit_zero hv)
  simpa only [sub_add_cancel,zero_add] using hh.add hu

def Lift (f : Filter α) (v : α → ℕ) (x : α → ι → Site) (X : ι → Point 2) :=
  ∀ i, Tendsto (fun a => point (v a) (x a i)) f (𝓝 (X i))

theorem Lift.coord (hx : Lift f v x X) (i : ι) (j : Fin 3) :
    Tendsto (fun a => ((x a i j):ℝ)/(2:ℝ)^(v a)) f (𝓝 (X i j)) := by
  simpa only [point_apply] using (tendsto_pi_nhds.mp (hx i) j)

theorem lift_index (hv : Tendsto v f atTop) (X : ι → Point 2) :
    Lift f v (fun a i => index (v a) (X i)) X :=
  fun _ => grid_limit hv tendsto_const_nhds

theorem Lift.dist (hx : Lift f v x X) (i j : ι) :
    Tendsto (fun a => dist (x a i) (x a j)/(2:ℝ)^(v a)) f (𝓝 (dist (X i) (X j))) := by
  simpa only [point_dist] using (hx i).dist (hx j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial
end
