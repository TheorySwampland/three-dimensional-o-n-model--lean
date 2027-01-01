module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.MoveGraph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.OrbitPrice

/-! In a fitted pattern the point of each magnetic leg identifies its slot. Equal multisets therefore allow a point and color preserving reindexing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Flow.Slot (Mass Room scale)
open Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 point_linear point_linear_apply embed_site site)
open Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Selection.Letter.Packet.Field.Annulus.Symmetry (factor)
open Acceleration.Menu (graph fold_apply wordGraph Fits location)
open Calibration.Symmetry
open Calibration.Symmetry.Cube (Same Cover probe push)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Mark.Group (pattern)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {m j n : ℕ}
    {p q : Flow.Pattern} {h : Room F u η γ} {o : F.Tables}
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (Y : Fin 2 → Mass F u)

def pins (F : Frame κ) (p : Flow.Pattern) (i : Fin p.size) : Mark.Leg :=
  (p.point i,F.ends.unit*Frame.unit.2,p.color i)

def shape (F : Frame κ) (p : Flow.Pattern) : Multiset Mark.Leg :=
  Finset.univ.val.map (pins F p)

theorem pins_injective (hu : 0 < u) (hp : Fits F u r m j n p) :
    Function.Injective (pins F p) := by
  intro i k he
  have hz : p.point i = p.point k := congrArg Prod.fst he
  by_contra hne
  have h₀ := hp.apart i k hne
  rw [hz,sub_self,norm_zero] at h₀
  have hx := mul_pos (scale F n).property hu
  exact (not_lt_of_ge h₀) (add_pos hx hx)

theorem pinned {p q : Flow.Pattern} (he : shape F p = shape F q) (i : Fin q.size) :
    ∃ k, pins F p k = pins F q i := by
  have hq : pins F q i ∈ shape F q := Multiset.mem_map.mpr ⟨i,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩
  rw [← he] at hq
  obtain ⟨k,_,hk⟩ := Multiset.mem_map.mp hq
  exact ⟨k,hk⟩

theorem enumerate (hu : 0 < u) (hp : Fits F u r m j n p) (hq : Fits F u r m j n q)
    (he : shape F p = shape F q) :
    ∃ e : Fin q.size ≃ Fin p.size,
      (∀ i, p.point (e i) = q.point i) ∧ (∀ i, p.color (e i) = q.color i) := by
  choose f hf using pinned he
  choose g hg using pinned he.symm
  let e : Fin q.size ≃ Fin p.size := ⟨f,g,fun i => pins_injective hu hq
    ((hg _).trans (hf i)),fun i => pins_injective hu hp ((hf _).trans (hg i))⟩
  exact ⟨e,fun i => congrArg Prod.fst (hf i),fun i => congrArg (fun z => z.2.2) (hf i)⟩

include hi in
theorem shape_reads (hp : Fits F u r m j n p) (hq : Fits F u r m j n q)
    (he : shape F p = shape F q) :
    Same h o (wordGraph h p r m j n Y) (wordGraph h q r m j n Y) := by
  have hu := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) h.lower
  obtain ⟨e,ha,hb⟩ := enumerate hu hp hq he
  rw [wordGraph,wordGraph,dite_eq_left hp,dite_eq_left hq]
  have hc : (Y ∘ p.color) ∘ e = Y ∘ q.color := funext fun i => congrArg Y (hb i)
  rw [← hc]
  exact reindexed hi hp.layout hq.layout e (fun i => congrArg
    (location r (scale F j).val m) (ha i)) (fun _ => rfl) _

variable {O : Flow.Family}

def coefficient (Y : Fin 2 → Mass F u) (h : Room F u η γ) (o : F.Tables)
    (r : ℝ) (m j n : ℕ) (O : Flow.Family) (v : Multiset Mark.Leg) : ℝ :=
  if hv : ∃ p : Flow.Pattern, Fits F u r m j n p ∧ shape F p = v then
    probe h o O (wordGraph h hv.choose r m j n Y)
  else 0

def mixed (Y : Fin 2 → Mass F u) (h : Room F u η γ) (o : F.Tables)
    (r : ℝ) (m j n : ℕ) (O : Flow.Family) : Mark.Space ℝ →ₗ[ℝ] ℝ :=
  functional (coefficient Y h o r m j n O)

include hi

theorem mixed_word (ho : Cube.Cover F u O) (hp : Fits F u r m j n p) :
    mixed Y h o r m j n O (Mark.word ℝ (p.at F.ends.unit Frame.unit)) =
      probe h o O (wordGraph h p r m j n Y) := by
  have hh : Mark.word ℝ (p.at F.ends.unit Frame.unit) =
      ∏ i, Mark.token ℝ (pins F p i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    change Mark.token ℝ ((0 : QFTInfra.Foundation.Point 2)+(1:ℝ) • p.point i,
      F.ends.unit*Frame.unit.2,p.color i) = _
    rw [one_smul,zero_add]
    rfl
  rw [hh,mixed,functional_finset]
  have hv : ∃ q : Flow.Pattern, Fits F u r m j n q ∧ shape F q = shape F p :=
    ⟨p,hp,rfl⟩
  change coefficient Y h o r m j n O (shape F p) = _
  rw [coefficient,dite_eq_left hv]
  exact shape_reads hi Y hv.choose_spec.1 hp hv.choose_spec.2 O ho

theorem mixed_column [Fintype κ] (ho : Cube.Cover F u O)
    (hf : ∀ i, Fits F u r m j n (F.ends.inner i)) (a : κ → ℝ) :
    mixed Y h o r m j n O (Mark.fill (Mark.column F ℝ) a) =
      probe h o O (graph h r m j n Y a) := by
  simp only [Mark.fill_apply,Mark.column,Frame.lowWord,map_sum,map_smul,
    Algebra.algebraMap_self,RingHom.id_apply,Acceleration.Menu.graph,fold_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (Finset.sum_congr rfl fun z _ =>
    congrArg (_ • ·) (mixed_word hi Y ho (hf z)))

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
