module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Marker.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the pressure allowance for the band sampling estimate -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open Filter StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit)
open Frequency (mass)
open scoped Matrix.Norms.L2Operator

/-- A bound for the fixed finite angular sampling experiment when the
ordinary and tilted windows share a common pressure allowance. -/
def SampleBound (J : ℕ) : Prop :=
  ∀ L R r m n : ℕ, 8*(mass+1) ≤ m → 0 < m → 2 ≤ r → J*m ≤ r →
    32*r ≤ R → 64*R ≤ L → 100*m < L →
    ∀ a₀ : ℝ,
      Plate.Budget n (2*m) (markerPeriod L) (markerPeriod L) (markerPeriod L) a₀ m →
      Plate.Window (markerPeriod L) L r (2*m) →
      ∀ (j : Fin 2) (a : Sweep.Site) (M : Marks n),
        Facing j L R a M.X.s M.Y.s → M.X.bar = false → M.Y.bar = false → ∀ odd : Bool,
        ‖(Chess.small (Chess.signal odd m (Word.pair (4*L-1) (4*L-1) L n a M.X.M M.Y.M))).trace‖ ≤
          Real.exp (Chess.price (4*L-1) (4*L-1) (4*L-1) - 16*m)

private theorem budget {L m n : ℕ} {a : ℝ} (hL : 0 < L) (hm : 0 < m) (hroom : m ≤ L)
    (hp : Price n (2*m) (16*L) a)
    (hc : (8*(L:ℝ))^3*a ≤ (8*(L:ℝ))^3*Flat.pressure + m) :
    Plate.Budget n (2*m) (markerPeriod L) (markerPeriod L) (markerPeriod L) a m := by
  have hT := markerPeriod_val hL
  have hsize : 2*m ≤ (markerPeriod L).val := by rw [hT]; omega
  have heven : Even (markerPeriod L).val := ⟨4*L, by rw [hT]; omega⟩
  refine ⟨?_, by omega, hsize, hsize, dvd_rfl, dvd_rfl, heven, heven, ?_⟩
  · rw [hT, show 2*(8*L) = 16*L by omega]
    exact hp
  · rw [hT]
    push_cast
    calc
      _ = (8*(L:ℝ))^3*a - (8*(L:ℝ))^3*Flat.pressure := by ring
      _ ≤ _ := by linarith only [hc]

private theorem window {L R r m : ℕ} (hL : 0 < L) (hLR : 64*R ≤ L)
    (hrR : 32*r ≤ R) (hmr : 2*m ≤ r) : Plate.Window (markerPeriod L) L r (2*m) := by
  have hT := markerPeriod_val hL
  refine ⟨hmr, by omega, ?_, ⟨8, by decide, by decide, ?_⟩⟩
  · rw [hT]
    omega
  · exact hT.symm

/-- The finite sampling bound implies the uniform band estimate at every
fixed aspect ratio. -/
theorem estimate_of_sample (J : ℕ) (hJ : 2 ≤ J) (hf : SampleBound J) : Estimate := by
  intro H hH
  refine ⟨32*J, by omega, ?_⟩
  intro D hD
  obtain ⟨N,hN⟩ := exists_nat_ge (8*(mass+1))
  let R₀ : ℕ+ := ⟨D*N+1, Nat.succ_pos _⟩
  have hwidth := (eventually_ge_atTop R₀).filter_mono Cylinder.Shape.widths_le
  filter_upwards [Price.at_scale H D hH hD, hwidth] with R hp hR
  intro m hJm hRm
  let L := 64*H*R.val
  let r := R.val/32
  have hN' : N ≤ m := Nat.le_of_mul_le_mul_left
    ((show D*N ≤ R.val from by exact (Nat.le_succ _).trans hR).trans hRm) hD
  have hm₀ : 0 < m := Nat.pos_of_ne_zero fun h => by
    simp [h] at hRm
  have hmass : 8*(mass+1) ≤ (m:ℝ) := hN.trans (by exact_mod_cast hN')
  have hJr : J*m ≤ r := by
    change J*m ≤ R.val/32
    rw [mul_assoc] at hJm
    omega
  have hmr : 2*m ≤ r := (Nat.mul_le_mul_right m hJ).trans hJr
  have hr₀ : 2 ≤ r := by omega
  have hrR : 32*r ≤ R.val := by dsimp [r]; omega
  have hL' : 64*R.val ≤ L := by
    calc
      64*R.val = 64*1*R.val := by simp
      _ ≤ L := Nat.mul_le_mul_right R.val (Nat.mul_le_mul_left 64 (Nat.succ_le_of_lt hH))
  have hL₁ : 100*m < L := by omega
  have hL₀ : 0 < L := by omega
  have hw := window hL₀ hL' hrR hmr
  have hp' := hp m (by omega) hRm
  have hfit (q : Finset Bit) : ∀ᶠ n : ℕ in atTop, ∀ z ∈ q, z.2 < n :=
    (eventually_all_finset q).mpr fun z _ => eventually_gt_atTop _
  intro j a s t hface X Y hX hY odd
  filter_upwards [hp', hfit s, hfit t] with n hn hs ht
  obtain ⟨a₀,ha₀,hc⟩ := hn
  let M := Marks.ofMatrix X Y hX hY hs ht
  exact hf L R.val r m n hmass hm₀ hr₀ hJr hrR hL' hL₁ a₀
    (budget hL₀ hm₀ (by omega) ha₀ hc) hw j a M hface rfl rfl odd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
