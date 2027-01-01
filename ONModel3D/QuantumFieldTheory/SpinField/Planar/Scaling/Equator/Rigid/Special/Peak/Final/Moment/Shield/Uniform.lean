module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a common visit and finite reference distance for both possible centers. The cost constant and the minimum reference radius may depend on the requested power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open Stress.Fixed.Construction.Response (mesh)
open Critical.Interaction hiding radius
open Rigid.Special (primaryLaws)
open Stress.Fixed.Gap.Report (unit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ℱ O : Set (FieldLaw 2)} {m N : ℕ} {b C W A r D : ℝ} {F : Frame}
    {x c : Point 2} {f g : Point 2 → ℝ}

def Visit (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (O : Set (FieldLaw 2)) (F : Frame) (W : ℝ) :=
  ∀ j : ℕ, exp F.t ≤ j → (j:ℝ) ≤ 4*W*exp F.t → law ν S (probeUnit ν S p) (mesh j) ∈ O

def Supply (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (O : Set (FieldLaw 2)) (b D C : ℝ) (m N : ℕ) :=
  ∀ (F : Frame) (W A r : ℝ), F.ν = ν → 0 ≤ F.t → (N:ℝ) ≤ exp F.t →
    Visit ν S p O F W → 1 ≤ A → D ≤ r → 4*r*A + 3 ≤ W/4 →
    ∃ R d : ℕ, A * exp F.t ≤ R ∧ (d:ℝ) ≤ 4*r*A*exp F.t ∧
      ∀ a : Site → ℝ, 0 ≤ a → (∀ i ∈ box d, b*F.cellUnit ≤ a i) →
        ∀ᶠ Ω : Finset Site in atTop, Shield.Screened Ω a R d (C/r^m)

theorem supply (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : ℱ ⊆ primaryLaws ν S p) (hc : IsCompact ℱ) (hb : 0 < b) (m : ℕ) :
    ∃ D ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ O, IsOpen O ∧ ℱ ⊆ O ∧ ∃ N, Supply ν S p O b D C m N := by
  obtain ⟨K,hK,O,ho,hi,N₀,h₀⟩ := Shield.screen hν hS hp hF hc m
  obtain ⟨J,_,hj⟩ := Source.Strong.price_unit hν
  obtain ⟨q,hq⟩ := exists_nat_gt (max 2 (K*J/b))
  have hq' : 2 ≤ q := by exact_mod_cast (show (2:ℝ) ≤ q from (le_max_left _ _).trans hq.le)
  obtain ⟨C,hC,hc⟩ := h₀ q hq'
  have ht : 1 ≤ 1024^2*(q:ℝ) := by exact_mod_cast (show 1 ≤ 1024^2*q by omega)
  refine ⟨_,ht,C,hC,O,ho,hi,N₀,?_⟩
  intro F W A r hF ht' hN hv hA hr hu
  let n := ⌈A*exp F.t⌉₊
  have hr' := ht.trans hr
  have he : exp F.t ≤ n :=
    (le_mul_of_one_le_left (exp_pos _).le hA).trans (Nat.le_ceil _)
  have hn : N₀ ≤ n := Nat.cast_le.mp (hN.trans he)
  have h₁ : A*exp F.t ≤ ((q*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by exact_mod_cast (show 1 ≤ q by omega)))
  have h₂ := Source.Strong.outer_size hr' hA ht'
  refine ⟨q*n,⌈r⌉₊*n,h₁,h₂,fun a ha hδ => ?_⟩
  have hm : 1024^2*q ≤ ⌈r⌉₊ := by exact_mod_cast (hr.trans (Nat.le_ceil r))
  have hK' : K*(unit ν n)⁻¹ ≤ (q:ℝ)*(b*F.cellUnit) := by
    have hJ := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt hq)
    refine (mul_le_mul_of_nonneg_left (hj _ hF _ he) hK.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hJ.le F.cellUnit_pos.le
  have hh : 4*r*A ≤ 4*W := by
    have := one_le_mul_of_one_le_of_one_le hr' hA
    linarith only [this,hu]
  have hs := hc _ hm n hn (fun j hj hw => hv j
    (he.trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (by omega : 0 < q)).trans hj)))
    ((Nat.cast_le.mpr hw).trans (h₂.trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le))))
    _ hK' a ha (fun i hi => hδ _ (Finset.mem_sdiff.mp hi).1)
  exact hs.mono fun _ hΩ => Source.Strong.screened_mono hΩ
    (div_le_div_of_nonneg_left hC.le (pow_pos (zero_lt_one.trans_le hr') _)
      (pow_le_pow_left₀ (zero_le_one.trans hr') (Nat.le_ceil _) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
