module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Curry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a fixed depth the visit dependence takes only finitely many
forms. This allows the threshold on visits to depend on the label in
the scalar comparison, even though the target is not simple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Filter Meet Meet.Weight Residue Residue.Restriction
open Network Finset Real
open scoped Topology

theorem uniform {σ T V : Type*} [MetricSpace V] {l : Filter σ} [l.NeBot]
    {U : T → σ → V} {z : T → V} {δ : ℝ}
    (hf : (Set.range U).Finite) (h : ∀ t, ∀ᶠ s in l, dist (U t s) (z t) ≤ δ) :
    ∀ᶠ s in l, ∀ t, dist (U t s) (z t) ≤ 3*δ := by
  have he : ∀ᶠ s in l, ∀ w ∈ Set.range U, ∀ t, U t = w → dist (U t s) (z t) ≤ 3*δ := by
    refine hf.eventually_all.mpr ?_
    rintro _ ⟨i,rfl⟩
    filter_upwards [h i] with s hs t ht
    obtain ⟨r,hi,hr⟩ := ((h i).and (h t)).exists
    rw [ht] at hr ⊢
    linarith only [hs,hi,hr,dist_triangle (U i s) (z i) (z t),
      dist_triangle_left (z i) (z t) (U i r),dist_comm (z i) (U i r),
      dist_comm (z t) (U i r)]
  exact he.mono fun _ hs t => hs _ ⟨t,rfl⟩ t rfl

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {F : Flow.Frame κ} {A u : ℕ → ℝ} {N : ℕ → ℕ} {β C : ℝ}
    {v : FormalMultilinearSeries ℝ ℝ X} {k : ℕ} {z : Table.Map F.Tone}
    {p : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    {f : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}

def arc (v : FormalMultilinearSeries ℝ ℝ X) (k : ℕ) (U : X → WordJet.Direction) : ℝ :=
  ((Arm.represent U).comp v).coeff k

theorem read_arc (hm : Layer.Matches l (Layer.chart F) A N
    (Layer.weigh F β (Arm.layers p)) f C)
    (v : FormalMultilinearSeries ℝ ℝ X) (k : ℕ) :
    ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s),
      ((f s j).comp v).coeff k t = (Layer.load F β t)⁻¹ * arc v k (p s j t) := by
  have he := (eventually_all_finset (Iic k)).mpr fun i _ => hm i
  filter_upwards [he] with s hs t ht j hj
  change Table.eval t (((f s j).comp v).coeff k) = _
  rw [arc,comp_coeff,comp_coeff,map_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h := hs _ (mem_Iic.mpr a.length_le) t ht j hj
  exact congrArg (fun q : Coeff X ℝ a.length => q (fun i => v.coeff (a.blocksFun i))) h

def Estimates (l : Filter ℕ) (F : Flow.Frame κ) (β : ℝ)
    (p : ℕ → ℕ → F.Tone → X → WordJet.Direction)
    (v : FormalMultilinearSeries ℝ ℝ X) (k : ℕ) (z : Table.Map F.Tone) : Prop :=
  ∀ D : ℕ, ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ t : Signal.Part F D, ∀ᶠ s in l,
    dist (arc v k (p s j t.val)) (Layer.load F β t.val * z t.val) ≤ ε

theorem Estimates.uniformly [l.NeBot] (h : Estimates l F β p v k z)
    (hf : ∀ j D, (Set.range fun t : Signal.Part F D => fun s => p s j t.val).Finite)
    (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ s in l, ∀ t, F.size t ≤ D →
      dist (arc v k (p s j t)) (Layer.load F β t * z t) ≤ ε := by
  filter_upwards [h D (ε/3) (by positivity)] with j hj
  have hu : (Set.range fun t : Signal.Part F D => fun s => arc v k (p s j t.val)).Finite :=
    ((hf j D).image (fun g => fun s => arc v k (g s))).subset fun _ ⟨t,ht⟩ =>
      ⟨_,⟨t,rfl⟩,ht⟩
  filter_upwards [uniform hu hj] with s hs t ht
  exact (hs ⟨t,ht⟩).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
