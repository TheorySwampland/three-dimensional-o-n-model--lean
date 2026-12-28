module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Diameter

/-! A block of magnetic windows in the punctured ball may overlap
itself. Only almost every point configuration is required to be
injective. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT Scaling.Collision

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic)
open Insertion.Radial (state)
open Stress.Geometry

variable {a b : Block}

def Interior (a : Block) : Prop :=
  a.good ∧ ∀ i, ∀ y ∈ tsupport ⇑(a.f i), radius y < 1

def raw (hm : HasProducts μ) (a : Block) : Space μ := Law.product hm a.tests

def packet (K : Kernel 2) (Δ : ℝ) (a : Block) (x : Config 2 a.n) : Magnetic K Δ :=
  mass a.f x • state (magneticExtension K) Δ a.l x

def radial (K : Kernel 2) (Δ : ℝ) (a : Block) : Magnetic K Δ :=
  Packet.value volume (packet K Δ a)

theorem Interior.good (ha : Interior a) {x : Config 2 a.n}
    (hx : Function.Injective x) (hf : mass a.f x ≠ 0) : Insertion.Radial.Good x := by
  have he (i) : x i ∈ tsupport ⇑(a.f i) :=
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp hf i (Finset.mem_univ _))
  exact ⟨hx, fun i => (ha.1 i).nonzero (he i), fun i => ha.2 i _ (he i)⟩

theorem state_measurable (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) :
    StronglyMeasurable (state (magneticExtension K) Δ l) := by
  let s := {x : Config 2 n | Insertion.Radial.Good x}
  have hs : MeasurableSet s := (Insertion.Radial.good_open n).measurableSet
  have hi : ContinuousOn (state (magneticExtension K) Δ l) s :=
    fun _ hx => (Insertion.Radial.state_smooth hc l hx).continuousAt.continuousWithinAt
  refine stronglyMeasurable_of_restrict_of_restrict_compl hs
    (continuousOn_iff_continuous_domRestrict.mp hi).stronglyMeasurable ?_
  have he : sᶜ.domRestrict (state (magneticExtension K) Δ l) = fun _ => 0 := by
    funext x
    exact dite_eq_right (show ¬ Insertion.Radial.Good x.val from x.property)
  rw [he]
  exact stronglyMeasurable_const

theorem packet_measurable (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (a : Block) : StronglyMeasurable (packet K Δ a) := by
  have he : Continuous (mass a.f) := by unfold mass; fun_prop
  exact he.stronglyMeasurable.smul (state_measurable hc a.l)

theorem inner_raw (hm : HasProducts μ) (a b : Block) :
    ⟪raw hm a, raw hm b⟫ = mixedMoment μ (a.join b).tests :=
  Law.inner_color hm a.l b.l a.f b.f

theorem invert_inner (hm : HasProducts μ) (hc : ConformalLaw μ Δ)
    (ha : a.good) (hb : b.good) :
    ⟪raw hm (a.invert Δ),raw hm (b.invert Δ)⟫ = ⟪raw hm a,raw hm b⟫ := by
  have h : (a.join b).good := Block.good_of (Block.compact_join ha.compact hb.compact)
    (Block.off_join ha.off hb.off)
  rw [inner_raw, inner_raw]
  refine Eq.trans ?_ (Block.invert_law hc h).mixedMoment_eq.symm
  exact congrArg (fun d : Block => mixedMoment μ d.tests)
    (Block.map_join (Multiple.Expansion.Window.kelvin Δ) a b).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window
end
