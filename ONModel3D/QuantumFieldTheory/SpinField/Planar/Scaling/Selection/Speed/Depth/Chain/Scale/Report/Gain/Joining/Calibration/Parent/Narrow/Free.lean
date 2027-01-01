module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Charge

/-! Read the empty packet before and after its free channel edit
when only the protected inner cell separates it from the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow

section

open Finset Network Network.Flow Acceleration Function
open Letter.Period.Magnetic
open Report (zone)
open Slot (Local Mass point Room)
open Cluster (Scheme)
open Initial (Tested)
open Symmetry.Cube (probe delayed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ t γ : ℝ} {m n : ℕ} {η : Wide}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (h : Room F u η γ) (o : F.Tables) (b : Gap.Physical.Block F m u t)
    {O : Family} (hO : Symmetry.Cube.Cover F (r*(1/2+δ)) O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))

include hO hi

theorem free_location (x : ↥(zone m t) → Local F u) :
    b.test η h.fit.one (probe h o (delayed F (l.index+1) O)) (fun j => point η (x j)) =
      view h o g.room z O r (Free.build g l η z (zone m t)
        (point η ∘ (x ∘ Free.index z (zone m t)))) := by
  rw [Free.point_build,view_point]
  change probe h o _ (b.build η h.fit.one (fun j => point η (x j))) = _
  rw [b.point_build,← delay l h o hi hO,Gap.Fan.outer,ContinuousLinearMap.comp_apply,
    ← shrink l h g.room,narrow,Zoom.move_point,widen_point]
  exact Narrow.permutes h o hi hO g.room _ _ (Free.joined g l z b x).symm

theorem free_direct (W : ↥(zone m t) → Mass F u) :
    b.test η h.fit.one (probe h o (delayed F (l.index+1) O)) W =
      view h o g.room z O r (Free.build g l η z (zone m t) (W ∘ Free.index z (zone m t))) := by
  let e := Free.index z (zone m t)
  let T := probe h o (delayed F (l.index+1) O)
  have ht : Tested T := ⟨_,fun _ => rfl⟩
  have hid : Gap.Array.Identifies (Initial.Tested (Ω := Local F u)) (point η) :=
    fun _ _ ha hb => ha.ext_point η hb
  have hh := Free.tested g l η z (zone m t) (view_tested (r := r) h o g.room z O)
  refine Gap.Array.verify (f := e) (e := (0 : Mass F u)) hid
    (b.tested (η := η) h.fit.one ht) hh e.injective ?_ W ?_
  · intro X _ hx
    choose x he using hx
    have hk : X = (fun i => point η ((x ∘ e.symm) i)) := by
      funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [he,comp_apply,Equiv.symm_apply_apply]
    rw [hk]
    exact free_location g l z h o b hO hi _
  intro i he
  exact (he (e.surjective i)).elim

end

section

open Finset Network Network.Flow Acceleration Function
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (zone)
open Slot (Mass Room)
open Cluster (Scheme)
open Recovery.Letter (Word)
open Symmetry.Cube (probe delayed)
open Precision.Raise (word child_free child_cover Record)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ t γ : ℝ} {m n : ℕ} {η : Wide}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (S : Finset (Grid m)) (h : Room F u η γ) (o : F.Tables)
    (b : Gap.Physical.Block F m u t) (d : Entries A F (r*(1/2+δ)) r)
    (U : A → Mass F u) (pad : A) (f : Word A m → ℝ)

theorem free_read {O : Family} (hO : Symmetry.Cube.Cover F (r*(1/2+δ)) O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width)) :
    view h o g.room z O r (Free.emptyPacket g l z (zone m t) d U pad f η) =
      ∑ w, Gap.Array.extend (zone m t) pad
        (Gap.Array.row (b.test η h.fit.one (probe h o (delayed F (l.index+1) O))) (fun _ => U)) w *
          f w := by
  rw [Free.emptyPacket,← Equiv.sum_comp (Free.records (A := A) H z (zone m t)),map_sum,Gap.Array.sum_extend]
  refine sum_congr rfl fun w _ => ?_
  rw [Free.read_word,Free.raw_record,map_smul,smul_eq_mul,mul_comm]
  exact congrArg (· * _) (free_direct g l z h o b hO hi (U ∘ w)).symm

end

open Network Network.Flow Acceleration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Report (zone)
open Cluster (Scheme)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J : ℝ}
    {η : Wide} {m n : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (z : Site) (pad : A)

theorem read_edit {O : Family} (hO : Symmetry.Cube.Cover F (r*(1/2+δ)) O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width)) (a : A) :
    view h o g.room z O r (Free.edit g l y p d z pad a) =
      changeRead l y p d z pad O a :=
  free_read g l z h o b.b d U pad _ hO hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow
end
