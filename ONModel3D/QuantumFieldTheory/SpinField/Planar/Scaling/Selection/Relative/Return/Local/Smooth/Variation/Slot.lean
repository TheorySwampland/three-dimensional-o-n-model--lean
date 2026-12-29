module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Height
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! Moving one lattice coordinate changes just one translated factor.
The actual product is linear in that slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Restart.Layer (shiftMap)
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Product (groupedSeries groupedSeries_cons joint)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous

private theorem grouped_congr (J : List (Fin q)) {f g : Fin q → Test} {x y : Fin q → Site}
    (h : ∀ i ∈ J, linear (S (x i)) (f i) = linear (S (y i)) (g i)) :
    groupedSeries s J f x = groupedSeries s J g y := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    rw [groupedSeries_cons, groupedSeries_cons, h i (List.mem_cons_self ..)]
    exact congrArg _ (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem grouped_update_sub (J : List (Fin q)) (hJ : J.Nodup) (f : Fin q → Test)
    (x : Fin q → Site) (i : Fin q) (hi : i ∈ J) (g h : Test) :
    groupedSeries s J (Function.update f i g) x - groupedSeries s J (Function.update f i h) x =
      groupedSeries s J (Function.update f i (g-h)) x := by
  induction J with
  | nil => simp at hi
  | cons j J ih =>
    obtain ⟨hj, htail⟩ := List.nodup_cons.mp hJ
    by_cases hji : j = i
    · subst j
      have he (X : Test) : groupedSeries s J (Function.update f i X) x = groupedSeries s J f x := by
        apply grouped_congr
        intro k hk
        have hki : k ≠ i := fun hki => hj (hki ▸ hk)
        simp only [Function.update_of_ne hki]
      simp only [groupedSeries_cons, Function.update_self, he, map_sub]
      simp_rw [blend_comm _ (groupedSeries s J f x), ← Pair.multiplySeries_apply]
      rw [map_sub]
    · simp only [groupedSeries_cons, Function.update_of_ne hji, ← Pair.multiplySeries_apply]
      rw [← map_sub, ih htail (List.mem_cons.mp hi |>.resolve_left (Ne.symm hji))]

variable (v) in
def vary (a : Axis q) (f : Fin q → Test) : Fin q → Test :=
  Function.update f a.1 (increment v (Pi.single a.2 1) (f a.1))

private theorem sites_axis (z : Mesh q) (i j : Fin q) (l : Fin 3) :
    sites (z + Grid.axis (i,l)) j = if j = i then sites z j + Pi.single l 1 else sites z j := by
  funext k
  by_cases h : j = i
  · subst j
    simp [sites, Grid.axis, Pi.single_apply]
  · simp [sites, Grid.axis, h]

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

theorem joint_axis (f : Fin q → Test) (i : Fin q) (l : Fin 3) (z : Mesh q) :
    joint a M f (sites (z+Grid.axis (i,l))) - joint a M f (sites z) =
      joint a M (vary v (i,l) f) (sites z) := by
  let G := linear (S (Pi.single l 1)) (f i)
  have he :
      groupedSeries s (Product.indices q) f (sites (z+Grid.axis (i,l))) =
        groupedSeries s (Product.indices q) (Function.update f i G) (sites z) := by
    apply grouped_congr
    intro j _
    rw [sites_axis]
    by_cases h : j = i
    · subst j
      simp only [ite_true, Function.update_self, G, Product.shift_add_apply]
    · simp only [h, ite_false, Function.update_of_ne h]
  have hi : i ∈ Product.indices q := by simp [Product.indices]
  have hu : Function.update f i (f i) = f := by
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [Function.update_of_ne h]
  have ht := grouped_update_sub (s := s) _ Product.indices_nodup f (sites z) i hi G (f i)
  rw [hu] at ht
  unfold joint Product.observation vary
  rw [he, ← map_sub, ← map_sub, ht]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
