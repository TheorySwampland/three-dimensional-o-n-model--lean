module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face

open Filter MeasureTheory Critical NonGaussian StatisticalMechanics
open Stiffness.Markov (reindex)
open Recovery.Plane (Realization face space)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Embedding (lattice lattice_limit j j_realize relocate equal_vector)
open Outside (turn)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (family toWhole embed embed_toWhole nested_le)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field.Radial (System interior inward)
open Recovery.Layer.Match.Sphere (unit)
open Stress.Fixed (Observable IsBoundedObservable)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {N h : ℕ → ℕ}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {v : Ultra.sections (family ν)}

theorem magnetic {μ : FieldLaw 2}
    (q : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hu : (U : Filter ℕ) ≤ atTop)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hJ : Function.Surjective (j q hν hS ha hl hn hu (nested_le U hW) ht he))
    (hk : ∃ y, toWhole hν hW (ht.mono_left hu) y = Ultra.vector U v)
    {π' : ℕ → Ξ → Ω} {G' : Ξ → Field 2}
    (q' : Realization ρ ν.toMeasure μ π' G' (fun i => field S z (a i))) :
    ∃ x : space μ, Ultra.vector U (lattice q' x) = Ultra.vector U v := by

  obtain ⟨y,hy⟩ := hk
  obtain ⟨x,rfl⟩ := hJ y
  refine ⟨x,(equal_vector q' hu (lattice_limit q' hν hS ha hl hn x)
    (v := lattice q x) ?_).trans ?_⟩
  · exact relocate q q' (u := fun n => ((lattice q x).val n).val)
      (x := x.val) (lattice_limit q hν hS ha hl hn x)
  · apply (embed hν (nested_le U hW)).injective
    rw [← hy,embed_toWhole,j_realize]
    rfl

variable {Q : FieldLaw 2} {Δ c : ℝ} {R : Spacing} {P : interior Q 0 unit}
    {Z : ℕ → Observable}

/-- A single moving face and a single radial state suffice. The
surjectivity assumption concerns the original realization. -/
theorem mirror (q : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 (normalizedLaw Q)))
    (hn : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hJ : Function.Surjective (j q hν hS ha hl hn hu (nested_le U hW) ht he))
    (s : System Q Δ) (hc : Tendsto (fun i => (a i).val * (h i : ℝ)) atTop (𝓝 c))
    (hr : 1 ≤ R.val) (hR : R.val < c) (hh : ∀ᶠ i in atTop, N i < h i)
    (hZ : ∀ i, IsBoundedObservable (Z i)) (hP : Presents ν Z ρ π G N U P)
    (hv : ∀ᶠ i in atTop, ‖v.val i‖ = Stress.Fixed.Shell.mirror ν (Z i) (h i) ∧
      (⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[Z i ∘ reindex (turn (h i)) | face] σ : ℂ)))
    (hk : ∃ y, toWhole hν hW (ht.mono_left hu) y = Ultra.vector U v) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in U, Stress.Fixed.Shell.mirror ν (Z i) (h i) ≤
      ‖step Q Δ R.val⁻¹ (inward s 0 unit P)‖ + ε := by
  obtain ⟨τ,hτ,q'⟩ := Rotated.realization q hν hS ha hl hc
  obtain ⟨x,hx⟩ := magnetic q hν hS ha hl hn hu hW ht he hJ hk q'
  have hf := hv.filter_mono hu
  have hb := control q hτ q' hν hS ha hl hn s hc hr hR hh hu hZ hP
    (hf.mono fun _ hi => hi.2) hx
  intro ε hε
  filter_upwards [hf,(Ultra.norm_vector U v).eventually_le_const
    (hb.trans_lt (lt_add_of_pos_right _ hε))] with i hi he'
  exact hi.1.symm.trans_le he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face
end
