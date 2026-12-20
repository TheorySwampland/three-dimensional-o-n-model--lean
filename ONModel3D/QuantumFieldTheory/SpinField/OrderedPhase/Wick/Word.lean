module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ReflectedNull
public import NonzeroQFT.SpectralPacketSupport
public import NonzeroQFT.HankelMirrorVolume

/-! A word is a finite list of vector tests. Reflection positivity and
stationarity are imposed on their moments. This formulation also works
with finite lists of local observables beyond the original spin labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wick

open Critical (RealTest)

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror negativeDiagonalFieldMirror
    coordinate_packetNormal negativeDiagonal_packetNormal negativeDiagonal_isForwardNormal)

def Normal.mirror : Normal → FieldMirror
  | .axis i => coordinateFieldMirror i
  | .diagonal i j h => negativeDiagonalFieldMirror i j h

theorem Normal.mirror_level (w : Normal) : w.mirror.level = w.level := by cases w <;> rfl

theorem Normal.forward (w : Normal) : PacketNormal w.mirror w.vector := by
  cases w with
  | axis i => exact coordinate_packetNormal i
  | diagonal i j h =>
    have hn := negativeDiagonal_packetNormal i j h
    exact ⟨(negativeDiagonal_isForwardNormal i j h).reflected,hn.level_add,hn.level_smul,
      hn.level_reflect,by norm_num [vector,mirror,negativeDiagonalFieldMirror,h,h.symm]⟩

theorem Normal.level_add (w : Normal) (x y : Point 2) :
    w.level (x + y) = w.level x + w.level y := by
  rw [← w.mirror_level,w.forward.level_add]

theorem Normal.level_sub (w : Normal) (x y : Point 2) :
    w.level (x - y) = w.level x - w.level y := by
  rw [← w.mirror_level,w.forward.level_sub]

theorem Normal.level_smul (w : Normal) (t : ℝ) (x : Point 2) :
    w.level (t • x) = t * w.level x := by rw [← w.mirror_level,w.forward.level_smul]

theorem Normal.level_pos (w : Normal) : 0 < w.level w.vector := by
  rw [← w.mirror_level]
  exact w.forward.positive

theorem Normal.level_flip (w : Normal) (x : Point 2) :
    w.level (w.mirror.reflect x) = -w.level x := by rw [← w.mirror_level,w.forward.level_reflect]

structure Word (N : ℕ+) where
  n : ℕ
  test : Fin n → SpinTest N

variable {N : ℕ+}

def Word.read (a : Word N) (ω : Field N) : ℝ := ∏ i, ω (a.test i)

def Word.Positive (a : Word N) (w : Normal) : Prop :=
  (∀ i, HasCompactSupport (⇑(a.test i))) ∧
    ∀ i x, w.level x ≤ 0 → a.test i x = 0

def Word.translate (a : Word N) (x : Point 2) : Word N :=
  ⟨a.n,fun i => spatialShift (-x) (a.test i)⟩

def Word.flip (a : Word N) (w : Normal) : Word N :=
  ⟨a.n, fun i => SchwartzMap.compCLMOfContinuousLinearEquiv ℝ w.mirror.reflect (a.test i)⟩

theorem Word.translate_apply (a : Word N) (x : Point 2) (i : Fin a.n) (y : Point 2) :
    (a.translate x).test i y = a.test i (y-x) := spatialShift_apply _ _ _

theorem Word.flip_apply (a : Word N) (w : Normal) (i : Fin a.n) (y : Point 2) :
    (a.flip w).test i y = a.test i (w.mirror.reflect y) := rfl

def wordPair (μ : FieldLaw N) (a b : Word N) : ℝ :=
  ∫ ω, a.read ω * b.read ω ∂μ.toMeasure

def gram (μ : FieldLaw N) (w : Normal) (a b : Word N) (t : ℝ) : ℝ :=
  wordPair μ (a.flip w) (b.translate (t • w.vector))

theorem wordPair_eq (μ : FieldLaw N) (a b : Word N) :
    wordPair μ a b = mixedMoment μ (Fin.append a.test b.test) := by
  simp only [wordPair,Word.read,mixedMoment,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

structure MomentData (μ : FieldLaw N) : Prop where
  integrable : ∀ (n : ℕ) (f : Fin n → SpinTest N),
    Integrable (fun ω : Field N => ∏ i, ω (f i)) μ.toMeasure
  continuous : ∀ n, Continuous (fun f : Fin n → SpinTest N => mixedMoment μ f)
  stationary : ∀ (x : Point 2) {n : ℕ} (f : Fin n → SpinTest N),
    mixedMoment μ (fun i => spatialShift x (f i)) = mixedMoment μ f
  symmetry : ∀ (w : Normal) (a b : Word N),
    wordPair μ (a.flip w) b = wordPair μ a (b.flip w)
  positive : ∀ (w : Normal) (I : Type) [Fintype I] (c : I → ℝ) (a : I → Word N),
    (∀ i, (a i).Positive w) →
      0 ≤ ∑ i, ∑ j, c i * c j * wordPair μ (a i) ((a j).flip w)

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
