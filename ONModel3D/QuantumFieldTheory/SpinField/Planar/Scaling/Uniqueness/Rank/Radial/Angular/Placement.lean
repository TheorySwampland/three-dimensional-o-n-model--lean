module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Strong

/-! At an invalid placement set the insertion to zero. Continuity is
asserted only along valid placements with a valid limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

variable {X : Type*} {l : Filter X} {z : Config 2 n} {w : X → Config 2 n}

open scoped Classical

namespace Profile

variable (r : Profile K Δ)

def insert (s : ℝ) (q : Fin n → Bool) (hn : n ≤ 4) (z : Config 2 n) :
    Magnetic K Δ →L[ℝ] Magnetic K Δ :=
  if h : Place s z then (r.action (h.slice q) hn).map else 0

theorem insert_eq (q : Fin n → Bool) (hn : n ≤ 4) (h : Place s z) :
    r.insert s q hn z = (r.action (h.slice q) hn).map := by
  rw [insert,dite_eq_left h]

theorem moving (q : Fin n → Bool) (hn : n ≤ 4)
    (hw : ∀ᶠ x in l, Place s (w x)) (hz : Place s z) (ht : Tendsto w l (𝓝 z)) :
    (∃ C, ∀ᶠ i in l, ‖r.insert s q hn (w i)‖ ≤ C) ∧
    ∀ v, Tendsto (fun i => r.insert s q hn (w i) v) l (𝓝 (r.insert s q hn z v)) := by
  let u := fun x => if Place s (w x) then w x else z
  have hu (x) : Place s (u x) := by
    unfold u
    split
    · assumption
    exact hz
  have hwu : u =ᶠ[l] w := hw.mono fun _ h => ite_eq_left h
  have ht' := ht.congr' hwu.symm
  let A x := r.action ((hu x).slice q) hn
  have he : ∀ᶠ i in l, (A i).map = r.insert s q hn (w i) := by
    filter_upwards [hwu] with i hi
    rw [← show u i = w i from hi,r.insert_eq q hn (hu i)]
  constructor
  · obtain ⟨C,hC,hR⟩ := uniform Δ hn q hu hz ht'
    refine ⟨price Δ C (fun _ : Fin n => 1),?_⟩
    filter_upwards [he,hR] with i hi h
    rw [← hi]
    exact r.bound (A i) hC h
  intro v
  rw [insert_eq _ _ _ hz]
  refine (r.strong hn q hu hz ht' A (r.action _ hn) v).congr' ?_
  exact he.mono fun i hi => DFunLike.congr_fun hi v

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
