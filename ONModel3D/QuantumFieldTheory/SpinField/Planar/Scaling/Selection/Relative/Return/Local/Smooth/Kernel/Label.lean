module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Variation.Slot

/-! Coefficients of one label can vary with its frame held fixed.
The full formal scalar acts on the result through the stationary evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open scoped Classical Topology Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "Vector" => fun P : Label s => Band.EnergyIndex v P.cutoff P.energy → R

def Label.withVector (P : Label s) (u : Vector P) : Label s :=
  {P with vector := u}

def replaceVector (P : Fin q → Label s) (i : Fin q) (u : Vector (P i)) : Fin q → Label s :=
  Function.update P i ((P i).withVector u)

private def inputMap (P : Label s) (n : ℕ) : Vector P →ₗ[R] Test :=
  (C ((((width m:ℝ)^P.energy)^n)) : R) •
    P.frame.synth.comp (P.frame.correction^n).mulVecLin

private theorem batch_replace (P : Fin q → Label s) (i : Fin q) (u : Vector (P i)) (n : ℕ) :
    batch (replaceVector P i u) n = Function.update (batch P n) i (inputMap (P i) n u) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [batch, replaceVector, Function.update_self]
    rfl
  · simp only [batch, replaceVector, Function.update_of_ne h]

private theorem grouped_update_smul (J : List (Fin q)) (hJ : J.Nodup) (f : Fin q → Test)
    (x : Fin q → Site) (i : Fin q) (hi : i ∈ J) (c : R) (g : Test) :
    Product.groupedSeries s J (Function.update f i (c • g)) x =
      c • Product.groupedSeries s J (Function.update f i g) x := by
  induction J with
  | nil => simp at hi
  | cons j J ih =>
    obtain ⟨hj, htail⟩ := List.nodup_cons.mp hJ
    by_cases hji : j = i
    · subst j
      have he (X : Test) :
          Product.groupedSeries s J (Function.update f i X) x = Product.groupedSeries s J f x := by
        apply grouped_congr
        intro k hk
        have hki : k ≠ i := fun h => hj (h ▸ hk)
        simp only [Function.update_of_ne hki]
      simp only [Product.groupedSeries_cons, Function.update_self, he, map_smul]
      simp_rw [blend_comm _ (Product.groupedSeries s J f x), ← Pair.multiplySeries_apply]
      rw [map_smul]
    · simp only [Product.groupedSeries_cons, Function.update_of_ne hji, ← Pair.multiplySeries_apply]
      rw [ih htail (List.mem_cons.mp hi |>.resolve_left (Ne.symm hji)), map_smul]

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M

private theorem joint_vector_add (P : Fin q → Label s) (i : Fin q) (u w : Vector (P i))
    (n : ℕ) (x : Fin q → Site) :
    Product.joint a M (batch (replaceVector P i (u+w)) n) x =
      Product.joint a M (batch (replaceVector P i u) n) x +
        Product.joint a M (batch (replaceVector P i w) n) x := by
  let J := Product.indices q
  have hi : i ∈ J := by simp [J, Product.indices]
  have he := grouped_update_sub (s := s) J Product.indices_nodup (batch P n) x i hi
    (inputMap (P i) n u + inputMap (P i) n w) (inputMap (P i) n w)
  rw [add_sub_cancel_right] at he
  dsimp only [J] at he
  simp only [batch_replace, Product.joint, Product.observation, map_add (inputMap (P i) n)]
  rw [sub_eq_iff_eq_add.mp he, map_add, map_add]

private theorem joint_vector_smul (P : Fin q → Label s) (i : Fin q) (c : R)
    (u : Vector (P i)) (n : ℕ) (x : Fin q → Site) :
    Product.joint a M (batch (replaceVector P i (c • u)) n) x =
      a.eval M c * Product.joint a M (batch (replaceVector P i u) n) x := by
  have hi : i ∈ Product.indices q := by simp [Product.indices]
  simp only [batch_replace, Product.joint, Product.observation, map_smul,
    grouped_update_smul _ Product.indices_nodup _ _ i hi, smul_eq_mul, map_mul]

theorem kernel_vector_add (h : Available s) (P : Fin q → Label s) (i : Fin q)
    (u w : Vector (P i)) {x : Region q} (hx : x ∈ separated q) :
    kernel a M (replaceVector P i (u+w)) x =
      kernel a M (replaceVector P i u) x + kernel a M (replaceVector P i w) x := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub, map_add, sub_eq_zero]
  apply tendsto_nhds_unique (kernel_tendsto a M h (replaceVector P i (u+w)) L hx)
  have hu := kernel_tendsto a M h (replaceVector P i u) L hx
  have hw := kernel_tendsto a M h (replaceVector P i w) L hx
  exact (hu.add hw).congr fun n => by rw [gridRead, gridRead, gridRead, joint_vector_add, map_add]

theorem kernel_vector_smul (h : Available s) (P : Fin q → Label s) (i : Fin q)
    (c : R) (u : Vector (P i)) {x : Region q} (hx : x ∈ separated q) :
    kernel a M (replaceVector P i (c • u)) x =
      a.eval M c * kernel a M (replaceVector P i u) x := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub, sub_eq_zero]
  apply tendsto_nhds_unique (kernel_tendsto a M h (replaceVector P i (c • u)) L hx)
  let L' : Dual ℝ B := L.comp (LinearMap.mulLeft ℝ (a.eval M c))
  exact (kernel_tendsto a M h (replaceVector P i u) L' hx).congr fun n => by
    rw [gridRead, gridRead, joint_vector_smul]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
