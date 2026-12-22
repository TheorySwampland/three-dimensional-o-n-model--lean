module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Frame

/-! Translations preserve the limiting point values. Moving the left word across the form reflects and reverses the offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

open QFTInfra.LatticeMaximalCorrelation (translate)

theorem stationary (hν : IsFreeBoundaryState betaChi ν) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (x : Fin k → Site) (z : Site) :
    Cartesian.lattice ν R q b (fun i => z + x i) = Cartesian.lattice ν R q b x := by
  have hm := (Threshold.reflected hν).1.stationary z
  have he := integral_map hm.aemeasurable (observable_cont ν R q b x).aestronglyMeasurable
  rw [hm.map_eq] at he
  refine Eq.trans ?_ he.symm
  exact integral_congr_ae (.of_forall fun σ => observable_map ν R q b x (z + ·) σ)

theorem move (h : Limit.Joint ν η f v) [f.NeBot] (q : Fin k → Label) (b : Fin k → Fin 2)
    {X : Config 2 k} (hx : Function.Injective X) (A : Point 2) :
    Cartesian.limit ν f v q b (fun i => A + X i) = Cartesian.limit ν f v q b X := by
  have ht := lift_index h.grows X
  let z := fun a i => index (v a) A + index (v a) (X i)
  have hl : Lift f v z (fun i => A + X i) := by
    intro i
    simp only [z,point_add]
    exact (grid_limit h.grows tendsto_const_nhds).add (ht i)
  have hm : Function.Injective (fun i => A + X i) := fun _ _ he => hx (add_left_cancel he)
  refine tendsto_nhds_unique (Cartesian.moving h (u := id) tendsto_id q b hm hl)
    ((Cartesian.moving h (u := id) tendsto_id q b hx ht).congr fun a => ?_)
  exact (stationary h.free _ q b _ _).symm

open Critical.Rotation (half displacement)
variable {P : Frame}

abbrev Offset (P : Frame) :=
  Critical.Reconstruction.offsets P.mirror.reflect (half P.mirror)

def adj (a : Offset P) : Offset P :=
  ⟨-P.mirror.reflect a.val,a.property.2,by
    simpa only [map_neg,P.mirror.reflect_involutive a.val,neg_neg] using a.property.1⟩

theorem forward (a : Offset P) : 0 ≤ P.mirror.level a.val := by
  by_contra! hn
  let x := (-(1:ℝ)/2) • a.val
  have hx : 0 < P.mirror.level x := by
    unfold x
    rw [P.packet.level_smul]
    linarith
  have hu : 0 < P.mirror.level (x + a.val) :=
    a.property.1 1 (fun _ => x) (fun _ => hx) 0
  rw [P.packet.level_add,show x = (-(1:ℝ)/2) • a.val from rfl,P.packet.level_smul] at hu
  linarith

def shift (w : Side P) (a : Offset P) : Side P where
  n := w.n
  label := w.label
  color := w.color
  pos := fun i => w.pos i + a.val
  injective := fun _ _ he => w.injective (add_right_cancel he)
  positive := a.property.1 _ w.pos w.positive

theorem shift_zero (w : Side P) : shift w 0 = w := by
  cases w
  simp [shift]

theorem shift_add (w : Side P) (a b : Offset P) :
    shift (shift w b) a = shift w (a+b) := by
  unfold shift
  simp only [AddSubmonoid.coe_add]
  congr 1
  funext i
  rw [add_assoc,add_comm b.val]

theorem shift_entry (h : Limit.Joint ν η f v) [f.NeBot] (w u : Side P) (a : Offset P) :
    entry ν f v (shift w a) u = entry ν f v w (shift u (adj a)) := by
  let Y := combine w (shift u (adj a))
  let A := P.mirror.reflect a.val
  have hu : combine (shift w a) u = fun i => A + Y i := by
    change Fin.append (fun j : Fin w.n => P.mirror.reflect (w.pos j + a.val)) u.pos =
      fun i => A + Fin.append (fun j => P.mirror.reflect (w.pos j))
        (fun j => u.pos j + -A) i
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left,Fin.append_left,map_add]
      exact add_comm _ _
    rw [Fin.append_right,Fin.append_right]
    abel
  rw [entry,entry,hu]
  exact congrArg Complex.ofReal (move h _ _ (distinct w (shift u (adj a))) A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
