module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Census
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark

/-! The arm on a vacant diagram and its vacuum correction agree coefficient by coefficient. The statement includes the first shell with no marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}

open Real (exp)


open Network.Flow (Hulled Tuning)
variable {ι : Type} [MeasurableSpace ι]
    {V V' : Hulled → Prop}

open Flow.Room (tag)
open Network.Flow.Joint.Density (bridgeMatrix)
open Meet.Resolvent (Sequence)
variable {o : F.Tables} {α : Wide}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

open PowerSeries (C)

open Frame (Place)
open Flow.Room (Opens Terminal)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

variable [Fintype ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {r : ℕ} {H : Flow.Family → ℝ}
    (s : F.Solvable ι N r o H) {δ θ : ℝ}
    {J : ℕ → ℝ} {d : ℕ → X}

open Network.Flow (vacant)
open Flow.Joint.Density.Annulus (vacant_join)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem vacant_count (F : Frame κ) (g : Flow.Sphere) : count F (vacant,g) = 0 := by
  change (Flow.sift (Flow.Touches F.protect) g vacant).1 = 0
  rw [Flow.Room.sift_card]
  exact sum_of_isEmpty (ι := Fin 0) _

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem vacant_free (F : Frame κ) (g : Flow.Sphere) : tag (vacant,g) ∉ F.blocked := by
  intro hb
  obtain ⟨i,_⟩ := Flow.Room.slot_index (Flow.Room.blocked_at hb).1
  exact Fin.elim0 i

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem vacant_grow (F : Frame κ) (Z : Flow.Family → Direction) (h : Z vacant = 1)
    (G : Flow.Sphere → Matrix κ κ Direction) (g : Flow.Sphere) (l : ℕ) (c : κ) :
    Limb.grow F Z G vacant g l c = 0 := by
  simp only [Limb.grow,vacant_join,h,one_mul,sub_self,mul_zero,sum_const_zero,zero_mul]

theorem raw_empty (Z : Flow.Family → Direction) (h : Z vacant = 1)
    (G : ℤ → Matrix κ κ Direction) (L : ℤ → Direction)
    (l : ℕ) (i : ι) (g : Flow.Sphere) : raw s Z G L l i (vacant,g) = 0 := by
  rw [raw,adjust,ite_eq_left (vacant_count F g)]
  have he (A : Hulled → Direction) (d : ℕ) : split F Z G A d (vacant,g) = A (vacant,g) := by
    cases d
    · rfl
    simp only [split,ite_eq_right (vacant_free F g)]
  rw [he]
  exact sum_eq_zero fun c _ => by rw [vacant_grow F Z h,mul_zero]

theorem empty (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (U : Family ℕ X (X →L[ℝ] (ι → ℝ)))
    (u m : ℕ) (x y : X) (a : ℤ) (b : ℕ) (p : Hulled) (hp : p.1.1 = 0) :
    packet s α R q U u m x y a b p = 0 := by
  obtain ⟨⟨n,w⟩,g⟩ := p
  change n = 0 at hp
  subst n
  have he : (⟨0,w⟩ : Flow.Family) = vacant :=
    congrArg (Sigma.mk 0) (funext fun i => Fin.elim0 i)
  rw [he,packet]
  have hz : Read.word o α R q u m x a vacant = 1 :=
    (Read.empty o α R q u m x a rfl).trans (map_one _)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  simp only [incident,raw_empty s _ hz,ite_self,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
