module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TimeGrowth

/-! Use the real and imaginary parts of both harmonics as four real scalar labels. Simultaneous permutations and translations preserve their separated kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical.Rotation (Positive Spaced Start prepend mirrorPair chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (insertionPointCenters)
open Half (Side Space gram axis)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}
    {i : Fin 3} {x : Config 2 k} {y : Config 2 l} {t : ℝ}

abbrev Tag := Fin (4 : ℕ+)

def charge : Tag → Label := ![.plus,.plus,.doublePlus,.doublePlus]
def color : Tag → Fin 2 := ![0,1,0,1]

def eval (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α)
    (v : α → ℕ) (a : Fin k → Tag) (x : Config 2 k) :=
  Cartesian.limit ν f v (charge ∘ a) (color ∘ a) x

theorem reorder (h : Limit.Joint ν η f v) [f.NeBot] (e : Fin l ≃ Fin k)
    (a : Fin k → Tag) (hx : Function.Injective x) :
    eval ν f v (a ∘ e) (x ∘ e) = eval ν f v a x := by
  have ht := lift_index h.grows x
  have hu := Cartesian.moving h (u := id) tendsto_id (charge ∘ a) (color ∘ a) hx ht
  have hv := Cartesian.moving h (u := id) tendsto_id (charge ∘ (a ∘ e)) (color ∘ (a ∘ e))
    (hx.comp e.injective) (lift_index h.grows (x ∘ e))
  refine tendsto_nhds_unique hv (hu.congr fun n => ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact (Equiv.prod_comp e (fun j => Cartesian.part (color (a j)) (Cartesian.amplitude ν
    (2^(v n)) (charge (a j)) (index (v n) (x j)) σ))).symm

theorem move (h : Limit.Joint ν η f v) [f.NeBot] (a : Fin k → Tag)
    (hx : Function.Injective x) (u : Point 2) :
    eval ν f v a (fun j => x j + u) = eval ν f v a x := by
  rw [show (fun j => x j + u) = fun j => u + x j from funext fun _ => add_comm _ _]
  exact Half.move h _ _ hx u

def word (a : Fin k → Tag) (x : Config 2 k) (hx : Positive i x) : Side (axis i) where
  n := k
  label := charge ∘ a
  color := color ∘ a
  pos := x
  injective := fun _ _ he => hx.2 (congrFun he i)
  positive := hx.1

theorem word_pair (a : Fin k → Tag) (b : Fin l → Tag) (hx : Positive i x) (hy : Positive i y) :
    Half.entry ν f v (word a x hx) (word b y hy) =
      (eval ν f v (Fin.append a b) (mirrorPair i x y) : ℂ) := by
  have he {Z : Type} (u : Tag → Z) :
      u ∘ (Fin.append a b) = Fin.append (u ∘ a) (u ∘ b) := by
    funext j
    refine Fin.addCases (fun p => ?_) (fun p => ?_) j <;> simp
  rw [eval,he charge,he color]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion
end
