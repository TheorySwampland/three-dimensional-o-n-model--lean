module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Mirrors
public import NonzeroQFT.SpectralPacketSupport

/-! Use the coordinate and both face diagonal mirrors on the same lattice state. Each side word consists of distinct points strictly in the open half space. -/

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

structure Frame where
  mirror : FieldMirror
  dir : Point 2
  packet : PacketNormal mirror dir
  state : ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)}, IsFreeBoundaryState betaChi ν →
    MirrorState ν mirror

def axis (i : Fin 3) : Frame :=
  ⟨_,_,coordinate_packetNormal i,fun h => MirrorState.axis (Threshold.reflected h).1 i⟩

def diagonal (i j : Fin 3) (hij : i ≠ j) : Frame :=
  ⟨_,_,diagonal_packetNormal i j hij,fun h =>
    MirrorState.diagonal (Threshold.reflected h).1 i j hij⟩

def negativeDiagonal (i j : Fin 3) (hij : i ≠ j) : Frame :=
  ⟨_,_,negativeDiagonal_packetNormal i j hij,fun h =>
    MirrorState.negativeDiagonal (Threshold.reflected h).1 i j hij⟩

structure Side (P : Frame) where
  n : ℕ
  label : Fin n → Label
  color : Fin n → Fin 2
  pos : Config 2 n
  injective : Function.Injective pos
  positive : ∀ i, 0 < P.mirror.level (pos i)

variable {P : Frame}

def vacuum (P : Frame) : Side P :=
  ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

def sites (w : Side P) (i : ℕ) := index i ∘ w.pos

def combine (w u : Side P) : Config 2 (w.n+u.n) :=
  Fin.append (P.mirror.reflect ∘ w.pos) u.pos

theorem distinct (w u : Side P) : Function.Injective (combine w u) := by
  rw [combine,Fin.append_injective_iff]
  refine ⟨P.mirror.reflect.injective.comp w.injective,u.injective,fun i j he => ?_⟩
  have hn := congrArg P.mirror.level he
  rw [Function.comp_apply,P.packet.level_reflect] at hn
  exact ((neg_lt_zero.mpr (w.positive i)).trans (u.positive j)).ne hn

theorem covers (h : Limit.Joint ν η f v) (w : Side P) :
    ∀ᶠ a in f, ∀ j, 0 < P.mirror.height (sites w (v a) j) := by
  apply eventually_all.mpr
  intro j
  have hh := (P.mirror.continuous_level.tendsto _).comp (lift_index h.grows w.pos j)
  filter_upwards [hh.eventually (lt_mem_nhds (w.positive j))] with a ha
  change 0 < P.mirror.level (point (v a) (sites w (v a) j)) at ha
  rw [point,P.mirror.level_grid] at ha
  exact_mod_cast pos_of_mul_pos_right ha (unit_pos _).le

def join (w u : Side P) (i : ℕ) :=
  Fin.append (P.mirror.site ∘ sites w i) (sites u i)

theorem lifted (h : Limit.Joint ν η f v) (w u : Side P) :
    Lift f v (fun a => join w u (v a)) (combine w u) := by
  intro j
  refine Fin.addCases (fun b => ?_) (fun b => ?_) j
  · have hh := (P.mirror.reflect.continuous.tendsto _).comp (lift_index h.grows w.pos b)
    simpa only [join,combine,Fin.append_left,Function.comp_def,point,sites,
      P.mirror.reflect_grid] using hh
  simpa only [join,combine,Fin.append_right,sites,Function.comp_apply]
    using lift_index h.grows u.pos b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
