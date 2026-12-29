module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! At positive time the translated finite-angle reading is contained
in a fixed physical rectangle at positive distance from the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Heat

open Critical Filter MeasureTheory Set StatisticalMechanics QFTInfra.Foundation UniqueCFT.Entropy
open Scaling.Equator.Plane (place digit)
open Recovery.Block.Unit (Near Rectangular)
open Recovery.Block.Placement (inside)
open Recovery.Plane.Contact (planePosition location_place)
open Recovery.Plane.Footprint (planeLift)
open Recovery.Plane.Hole (Reading)
open scoped Topology

abbrev planeSet : Set Site := Stiffness.Markov.level 0 0

def zeroPlane : Set (Point 2) := {x | x 0 = 0}

theorem plane_near (a : ℕ → Spacing) : Near zeroPlane a (fun _ => planeSet) := by
  have he (i : ℕ) : location (a i) ⁻¹' zeroPlane = planeSet := by
    ext x
    change (a i).val * (x 0 : ℝ) = 0 ↔ x 0 = 0
    rw [mul_eq_zero]
    simp [(a i).property.ne']
  simpa only [he] using Near.preimage zeroPlane a

/-- A physical forward translation of the input function through whole layers. -/
def movedValue (b : Reading) (m : ℕ) : SpinConfiguration 2 → ℝ :=
  b.value ∘ shift (Pi.single 0 (m : ℤ))

theorem moved_bound (b : Reading) (m : ℕ) (σ : SpinConfiguration 2) :
    |movedValue b m σ| ≤ 1 := b.le_one _

private theorem moved_depends {b : Reading} {m : ℕ} {A : Set Site}
    (hA : ∀ j ∈ b.s, (Pi.single 0 (m : ℤ) : Site) + place j.1 ∈ A) :
    DependsOn (movedValue b m) A := by
  intro σ τ h
  apply congrArg b.f
  funext j
  change digit j.val.2 (σ ((Pi.single 0 (m : ℤ) : Site) + place j.val.1)) =
    digit j.val.2 (τ ((Pi.single 0 (m : ℤ) : Site) + place j.val.1))
  rw [h _ (hA _ j.property)]

theorem heated_window {a : ℕ → Spacing} {m : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hm : Tendsto (fun i => (a i).val * (m i : ℝ)) atTop (𝓝 s))
    {D : Set ℂ} (hD : Bornology.IsBounded D) {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (b : ℕ → Reading)
    (hfit : ∀ᶠ i in U, ∀ j ∈ (b i).s, planePosition (a i) j.1 ∈ D) :
    ∃ E : Set (Point 2), Rectangular E ∧ Disjoint (closure E) (closure zeroPlane) ∧
      ∀ᶠ i in U, DependsOn (movedValue (b i) (m i)) (location (a i) ⁻¹' E) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hD
  let M := |R| + 1
  have hM : 0 < M := by dsimp [M]; linarith [abs_nonneg R]
  have hRM : R < M := by dsimp [M]; linarith [le_abs_self R]
  let u : Point 2 := ![s/2,-M,-M]
  let v : Point 2 := ![3*s/2,M,M]
  let E := inside u v
  have huv (i : Fin 3) : u i < v i := by
    fin_cases i <;> simp [u,v] <;> linarith
  have hE : Rectangular E := ⟨u,v,huv,Or.inl rfl⟩
  have hclose : closure E ⊆ {x : Point 2 | s/2 ≤ x 0} :=
    closure_minimal (fun x hx => (hx 0).1.le)
      (isClosed_le continuous_const (continuous_apply 0))
  have hz : IsClosed zeroPlane := isClosed_eq (continuous_apply 0) continuous_const
  have hdis : Disjoint (closure E) (closure zeroPlane) := by
    rw [hz.closure_eq]
    exact Set.disjoint_left.mpr fun x hx hy => by
      have h₁ : s/2 ≤ x 0 := hclose hx
      have h₂ : x 0 = 0 := hy
      linarith
  refine ⟨E,hE,hdis,?_⟩
  have hlo := (hm.eventually_const_lt (show s/2 < s by linarith)).filter_mono hu
  have hhi := (hm.eventually_lt_const (show s < 3*s/2 by linarith)).filter_mono hu
  filter_upwards [hlo,hhi,hfit] with i hil hih hii
  apply moved_depends
  intro j hj
  let w := planePosition (a i) j.1
  have hw : ‖w‖ ≤ R := hR _ (hii j hj)
  have hre := (Complex.abs_re_le_norm w).trans_lt (hw.trans_lt hRM)
  have him := (Complex.abs_im_le_norm w).trans_lt (hw.trans_lt hRM)
  change location (a i) ((Pi.single 0 (m i : ℤ) : Site) + place j.1) ∈ E
  have hpos : location (a i) ((Pi.single 0 (m i : ℤ) : Site) + place j.1) =
      Pi.single 0 ((a i).val * (m i : ℝ)) + planeLift w := by
    ext k
    have h := congrFun (location_place (a i) j.1) k
    change (a i).val * (place j.1 k : ℝ) = planeLift w k at h
    simp only [location,Pi.add_apply,Int.cast_add,mul_add,h]
    congr 1
    by_cases hk : k = 0
    · subst k
      simp
    · simp [Pi.single_eq_of_ne hk]
  rw [hpos]
  intro k
  fin_cases k
  · simpa [u,v,planeLift,Pi.add_apply] using And.intro hil hih
  · simpa [u,v,planeLift,Pi.add_apply,Pi.single_eq_of_ne] using abs_lt.mp hre
  · simpa [u,v,planeLift,Pi.add_apply,Pi.single_eq_of_ne] using abs_lt.mp him

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Heat
end
