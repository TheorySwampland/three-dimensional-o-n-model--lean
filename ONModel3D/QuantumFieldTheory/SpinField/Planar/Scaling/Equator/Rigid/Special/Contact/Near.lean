module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

/-! Choose all the one-spin projections before fixing a test word,
its colours or the separation scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw moment)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {ν : Mesh.Grid.Law} {m : ℕ}

theorem offset_inner (hm : 1 ≤ m) {z : Site} (hz : z ∈ offsets (64*m)) :
    z ∈ box (2048*m) ∧ 20*(m:ℝ) < ‖z‖ := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hz
  refine ⟨Discrete.Cover.box_le (by omega) h₁,?_⟩
  rw [mem_box_norm,not_le] at h₂
  exact lt_of_le_of_lt (by exact_mod_cast (show 20*m ≤ 64*m-1 by omega)) h₂

theorem entries (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B D κ : ℝ, 1 ≤ B ∧ 1 ≤ D ∧ 0 < κ ∧
    ∀ {m : ℕ} {U : Raw} {E : ℝ}, 1 ≤ m →
      (∀ i j, IsScalarProbe (fun ω => U ω i j)) →
      (∀ i j, DependsOn (fun ω => U ω i j) (box m : Set Site)) →
      (∀ i j, prediction (fun ω => U ω i j) m ≤ E / (m:ℝ)^3) →
      ∃ b : Fin 3 → Fin 3 → Site → ℝ,
      ∀ {R n : ℕ} (l : Fin n → Fin 2) (x : Fin n → Site) (k : Fin n),
        B * m ≤ R → Apart x R → ∀ z ∈ offsets (64*m), ∀ i j,
          |moment ν l x (fun ω => U ω i j) (x k+z) - b i j z * spinMoment ν l x| ≤
            (B * E * ((4096*(m:ℝ))/R)^κ * (D * magnet ν R)^n) / (m:ℝ)^3 := by
  obtain ⟨C,κ,hC,hκ,hs⟩ := Single.bound hν
  obtain ⟨B,D,hB,hD,h⟩ := Discrete.Common.near hν (zero_lt_one.trans_le hC) hs
  refine ⟨B,D,κ,hB,hD,hκ,?_⟩
  intro m U E hm hU hd hp
  choose b _ hb using fun i j (z : {z // z ∈ offsets (64*m)}) =>
    h hm (offset_inner hm z.property).1 (offset_inner hm z.property).2 (hU i j) (hd i j)
  refine ⟨fun i j z => if hz : z ∈ offsets (64*m) then b i j ⟨z,hz⟩ else 0,?_⟩
  intro R n l x k hR hx z hz i j
  simp only [dite_eq_left hz]
  have hpos : 0 < (R:ℝ) :=
    lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hB) (Nat.cast_pos.mpr hm)) hR
  have hmag := magnet_pos hν (Nat.cast_pos.mp hpos)
  refine (hb i j ⟨z,hz⟩ l x k hR hx).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hp i j) (zero_le_one.trans hB))
      (Real.rpow_nonneg (by positivity) κ)) (pow_nonneg
        (mul_nonneg (zero_le_one.trans hD) hmag.le) n)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
