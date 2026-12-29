module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
import Mathlib.Topology.Compactness.SigmaCompact

/-! The separated configurations relative to an insertion at zero
have a compact exhaustion that eventually contains a neighborhood
of every separated relative configuration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Filter QFTInfra.Foundation
open scoped Topology

private def separated (n : ℕ) : Set (Config 2 n) :=
  {y | Function.Injective (Fin.cons (0 : Point 2) y)}

private theorem separated_open (n : ℕ) : IsOpen (separated n) :=
  (Stress.Fixed.Construction.isOpen_injective_config (n+1)).preimage
    ((continuous_const (y := (0 : Point 2))).finCons
      (A := fun _ : Fin (n+1) => Point 2) (continuous_id (X := Config 2 n)))

private noncomputable def exhaustion (n : ℕ) : CompactExhaustion (separated n) := by
  let : LocallyCompactSpace (separated n) := (separated_open n).locallyCompactSpace
  exact CompactExhaustion.choice (separated n)

noncomputable def room (m n : ℕ) : Set (Config 2 n) :=
  (Subtype.val : separated n → Config 2 n) '' exhaustion n m

theorem room_compact (m n : ℕ) : IsCompact (room m n) :=
  ((exhaustion n).isCompact m).image continuous_subtypeVal

theorem room_distinct {m n : ℕ} {y : Config 2 n} (hy : y ∈ room m n) :
    Function.Injective (Fin.cons (0 : Point 2) y) := by
  obtain ⟨v,_,rfl⟩ := hy
  exact v.property

private theorem relative_injective {n : ℕ} {y : Config 2 n} {x : Point 2}
    (h : Function.Injective (Fin.cons x y)) :
    Function.Injective (Fin.cons (0 : Point 2) (relative y x)) := by
  have he : Fin.cons (0 : Point 2) (relative y x) =
      (fun v : Point 2 => v - x) ∘ Fin.cons x y := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => rfl
  rw [he]
  exact fun _ _ hj => h (sub_left_injective hj)

theorem room_covers {n : ℕ} {y : Config 2 n} {x : Point 2}
    (h : Function.Injective (Fin.cons x y)) :
    ∀ᶠ m : ℕ in atTop, n ≤ m ∧ room m n ∈ 𝓝 (relative y x) := by
  let v : separated n := ⟨relative y x,relative_injective h⟩
  obtain ⟨r,hr⟩ := (exhaustion n).exists_mem_nhds v
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop r] with m hnm hrm
  refine ⟨hnm,?_⟩
  change (Subtype.val '' exhaustion n m) ∈ 𝓝 (v : Config 2 n)
  exact (separated_open n).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr
    (mem_of_superset hr ((exhaustion n).subset hrm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
