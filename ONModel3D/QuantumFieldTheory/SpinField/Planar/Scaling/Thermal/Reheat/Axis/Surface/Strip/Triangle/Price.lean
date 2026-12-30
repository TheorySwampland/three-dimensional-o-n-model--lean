module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle.Pressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for the two thermal triangles and a flat extension at the same angular resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle

open Filter StatisticalMechanics PhaseDiagram
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Pressure.Thermal
open Planar.Recovery.Plane.Pressure.Thermal.Seam
open Planar.Recovery.Plane.Pressure.Thermal.Triangle
open scoped Matrix.Norms.L2Operator Topology

variable (β : Length.Band)

private theorem canonical_pos {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Network V E) (A : Finset E) (n : ℕ) : 0 < canonicalPartition β G n A := by
  classical
  unfold canonicalPartition
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun u _ => ?_) Finset.univ_nonempty)
  rw [Periodic.weight_sum]
  exact Real.exp_pos _

theorem positive (m L : ℕ+) (n : ℕ) :
    0 < canonicalPartition β (graph m L) n Finset.univ :=
  canonical_pos β (graph m L) Finset.univ n

theorem price :
    ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (m L : ℕ+) (k : ℕ),
        R ≤ m → m.val ≤ C*R.val → R ≤ L → L.val ≤ C*R.val → (k : ℝ) ≤ C*R.val →
        ∀ᶠ n in atTop,
          ‖Strip.Flat.layer β n (2*m) L‖^k * (canonicalPartition β (graph m L) n Finset.univ)^2 ≤
            Real.exp (((2*m.val : ℕ) : ℝ) * ((2*m.val+k : ℕ) : ℝ) * L.val * Strip.Flat.pressure β +
              K*L.val+ε*R.val) := by
  obtain ⟨K,hK,hpressure⟩ := pressure
  refine ⟨2*K,by positivity,?_⟩
  intro C ε hC hε
  let C' := 2*C+1
  let δ := (ε/2)/(C+1)
  have hC' : 0 < C' := by dsimp only [C']; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hCδ : C*δ ≤ ε/2 := by
    dsimp only [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < C+1)]
    nlinarith only [hε]
  filter_upwards [hpressure hC (show 0 < ε/4 by positivity),Periodic.periodic hC' hδ] with R hR hflat
  intro β m L k hm hm' hL hL' hk
  have hRpos : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  have hm₂ : R ≤ 2*m := by
    change R.val ≤ (2*m : ℕ+).val
    rw [PNat.mul_coe,PNat.val_ofNat]
    change R.val ≤ m.val at hm
    omega
  have hm₂' : ((2*m : ℕ+).val : ℝ) ≤ C'*R.val := by
    rw [PNat.mul_coe,PNat.val_ofNat,Nat.cast_mul,Nat.cast_ofNat]
    dsimp only [C']
    nlinarith only [hm',hRpos]
  have hr' : (R.val : ℝ) ≤ C'*R.val := by
    have hc : 1 ≤ C' := by dsimp only [C']; linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hRpos.le
  have hL'' : (L.val : ℝ) ≤ C'*R.val :=
    hL'.trans (mul_le_mul_of_nonneg_right (by dsimp only [C']; linarith) hRpos.le)
  filter_upwards [hR β m L hm hm' hL hL',hflat β R (2*m) L le_rfl hm₂ hL hr' hm₂' hL''] with n hn hn'
  have hN : 0 < ‖Strip.Flat.layer β n (2*m) L‖ := Strip.Flat.layer_norm_pos β n _ _
  have hP := positive β m L n
  have hNlog : Real.log ‖Strip.Flat.layer β n (2*m) L‖ ≤
      ((2*m : ℕ+).val : ℝ)*L.val*Strip.Flat.pressure β + δ := by
    apply (mul_le_mul_iff_of_pos_left hRpos).mp
    nlinarith only [(abs_le.mp hn'.1).2,hn'.2.1]
  have hδk : (k : ℝ)*δ ≤ ε/2*R.val := by
    calc
      _ ≤ (C*R.val)*δ := mul_le_mul_of_nonneg_right hk hδ.le
      _ = (C*δ)*R.val := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCδ hRpos.le
  have hvol :
      (k : ℝ)*(((2*m : ℕ+).val : ℝ)*L.val*Strip.Flat.pressure β) + 2*(2*m.val*m.val*L.val*Strip.Flat.pressure β) =
        (((2*m.val : ℕ) : ℝ) * ((2*m.val+k : ℕ) : ℝ) * L.val * Strip.Flat.pressure β) := by
    simp only [PNat.mul_coe,PNat.val_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [← Real.log_le_log_iff (mul_pos (pow_pos hN k) (pow_pos hP 2)) (Real.exp_pos _),
    Real.log_exp,Real.log_mul (pow_pos hN k).ne' (pow_pos hP 2).ne',
    Real.log_pow,Real.log_pow,Nat.cast_ofNat]
  calc
    _ ≤ (k : ℝ)*(((2*m : ℕ+).val : ℝ)*L.val*Strip.Flat.pressure β+δ) +
        2*(2*m.val*m.val*L.val*Strip.Flat.pressure β+K*L.val+(ε/4)*R.val) :=
      add_le_add (mul_le_mul_of_nonneg_left hNlog (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hn).2]) (by positivity))
    _ = (((2*m.val : ℕ) : ℝ) * ((2*m.val+k : ℕ) : ℝ) * L.val * Strip.Flat.pressure β) +
        (2*K)*L.val+ε/2*R.val+(k : ℝ)*δ := by
      rw [← hvol]
      ring
    _ ≤ _ := by linarith only [hδk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle
end
