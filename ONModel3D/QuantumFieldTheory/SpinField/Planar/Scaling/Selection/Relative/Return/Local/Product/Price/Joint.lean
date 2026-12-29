module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading

/-! Enumerate every label exactly once. One set of input norms
controls the terminal product and the actual one-step defect in
all separated configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Band.Path (amount amount_mono amount_nonneg)
open Band.Spectrum (rate_positive)

variable {q p : ℕ}

def indices (q : ℕ) : List (Fin q) := List.ofFn id

theorem indices_nodup : (indices q).Nodup := List.nodup_ofFn.mpr Function.injective_id

theorem indices_prod (w : Fin q → ℝ) :
    ((indices q).map w).prod = ∏ i, w i := by
  rw [indices,List.map_ofFn,List.prod_ofFn]
  rfl

def joint (f : Fin q → Test) (x : Fin q → Site) :=
  observation a M (indices q) f x

def defect (f : Fin q → Test) (x : Fin q → Site) :=
  a.eval M (reading s.dynamics.Q (stepError s (indices q) f x))

theorem joint_amount (s : Setup v r) (q : ℕ) (K W : ℝ) (k : ℕ) (hp : 2 ≤ p) :
    ∃ l j : ℕ, 2 ≤ j ∧ ∃ C ≥ (0:ℝ), ∀ n (y : Fin q → Site), Placed m K n y →
      ∀ f : Fin q → Test,
        amount v M k p (stepError s (indices q) f y) ≤
          C*(∏ i, amount v M l j (f i))*(b^(-W))^n ∧
        (n = 0 → amount v M k p (groupedSeries s (indices q) f y) ≤
          C*(∏ i, amount v M l j (f i))) := by
  obtain ⟨l,j,hj,C,hC,h⟩ :=
    step_decay s M K (indices q) indices_nodup k p hp _ (rate_positive v W)
  obtain ⟨θ,_,l',j',hj',D,hD,h'⟩ := growth_table (M := M) (K := K) s (indices q) k p hp
  refine ⟨max l l',max j j',hj.trans (le_max_left ..),max C D,hC.trans (le_max_left ..),?_⟩
  intro n y hy f
  let Z (i) := amount v M (max l l') (max j j') (f i)
  have hz : 0 ≤ ∏ i, Z i := prod_nonneg fun _ _ => amount_nonneg ..
  constructor
  · have hd := h n (Nat.zero_le _) y hy f Z
      (fun i => amount_mono hj (le_max_left ..) (le_max_left ..) (f i))
    rw [indices_prod,mul_right_comm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hz)
      (pow_nonneg (rate_positive v W).le _))
  intro hn
  subst n
  have hg := h' 0 le_rfl y hy f Z
    (fun i => amount_mono hj' (le_max_right ..) (le_max_right ..) (f i))
  rw [indices_prod,pow_zero,mul_one] at hg
  exact hg.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hz)
theorem joint_bound (L : Dual ℝ B) (q : ℕ) (K W : ℝ) :
    ∃ l j : ℕ, 2 ≤ j ∧ ∃ C ≥ (0:ℝ), ∀ n (y : Fin q → Site), Placed m K n y →
      ∀ f : Fin q → Test,
        |L (defect a M f y)| ≤ C*(∏ i, amount v M l j (f i))*(b^(-W))^n ∧
        (n = 0 → |L (joint a M f y)| ≤ C*(∏ i, amount v M l j (f i))) := by
  obtain ⟨k,p,hp,D,hD,h⟩ := reading_amount a M L
  obtain ⟨l,j,hj,C,hC,h'⟩ := joint_amount (M := M) s q K W k hp
  refine ⟨l,j,hj,D*C,mul_nonneg hD hC,fun n y hy f => ?_⟩
  obtain ⟨hx,hz⟩ := h' n y hy f
  constructor
  · refine (h _).trans ((mul_le_mul_of_nonneg_left hx hD).trans_eq ?_)
    simp only [mul_assoc]
  intro hn
  exact (h _).trans ((mul_le_mul_of_nonneg_left (hz hn) hD).trans_eq (mul_assoc ..).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
