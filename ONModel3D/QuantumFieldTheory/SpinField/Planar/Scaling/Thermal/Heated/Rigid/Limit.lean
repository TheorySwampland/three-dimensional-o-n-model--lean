module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! The moving point limit of the reading of a bond. The denominator
is the unmarked mean in the same row as the inserted covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Collision Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open Stress (position)
open QFTInfra.Foundation (Point Config)
open Heat.Kernel (Pair Position word)
open Reheat (profile row)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {hS : IsRawField S} {p : RealTest}
    {u k : ℕ → ℕ} {P Q : FieldLaw 2} {t η : ℝ} {d : Position}

def locate (a : Spacing) (x : Pair) : Position := (position a x.1,position a x.2)

def bond (_h : HeatedLimit ν S p (Unit.T ν) t u Q P) (i : ℕ) (x : Pair) (j : Fin 3) :=
  outer (row (Unit.T ν) t (u i)) (word x) (bondValue 2 (0,j)) / Unit.p ν (u i)

theorem outer_mark {p q : Charge Site} (hp : 0 < readCharge ν p) :
    outer ν p (Heat.cosine q) = Heat.mark (readCharge ν) p q / readCharge ν p := by
  rw [← outer_response,Heat.Angle.response,Heat.mark,Heat.Angle.pair]
  field_simp

private theorem bond_eq (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (i : ℕ) (x : Pair)
    (j : Fin 3) (hx : 0 < readCharge (row (Unit.T ν) t (u i)) (word x)) :
    Heat.Layer.observed h i 2 (word x) (0,j) /
      (Heat.Layer.multiplier h i ^ 2 * readCharge (row (Unit.T ν) t (u i)) (word x)) =
        bond h i x j := by
  have hc : Heat.cosine (Heat.Layer.edge (0,j)) = bondValue 2 (0,j) := Heat.cosine_bond _
  have hm : 0 < Heat.Layer.multiplier h i := (probeUnit _ _ _ _).property
  rw [Heat.Layer.observed_eq,bond,← hc,outer_mark hx,mul_assoc,mul_div_mul_left _ _ (sq_pos_of_pos hm).ne']
  change ((Unit.p ν (u i))⁻¹ * Heat.mark (readCharge (row (Unit.T ν) t (u i))) _ _) / _ = _
  ring

private theorem pair_charge (x : Pair) : Heat.Sign.charge (Heat.Sign.neutral 1) ![x.1,x.2] = word x := by
  change Heat.Sign.charge (Heat.Sign.append true (Heat.Sign.neutral 0)) ![x.1,x.2] = _
  rw [Heat.Sign.charge_positive]
  have he (x : Fin 0 → Site) : Heat.Sign.charge (Heat.Sign.neutral 0) x = 1 := by simp [Heat.Sign.charge]
  rw [he,mul_one]
  rfl

set_option maxHeartbeats 400000 in
theorem bond_limit (b : Insertion.Base ν S hS p)
    (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (hd : d.1 ≠ d.2) (ho : 0 ∈ Heat.Sensor.off d)
    {x : ℕ → Pair} (hk : Tendsto k atTop atTop)
    (hx : Tendsto (fun i => locate (reciprocal (u (k i)) (h.pos _)) (x i)) atTop (𝓝 d))
    (j : Fin 3) :
    Tendsto (fun i => bond h (k i) (x i) j) atTop (𝓝 (Heat.Sensor.density h d 0 0)) := by
  have hT := b.recovers.tendsto_T b.free b.nonzero
  have he := b.insertion h ht
  let a (i : ℕ) := reciprocal (u (k i)) (h.pos _)
  let y : Config 2 2 := ![d.1,d.2]
  let w (i : ℕ) : Fin 2 → Site := ![(x i).1,(x i).2]
  have hw : Tendsto (fun i => position (a i) ∘ w i) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · exact hx.fst_nhds
    exact hx.snd_nhds
  have hi : Function.Injective y := Heat.Insertion.pair_injective hd
  have hv : ∀ i, 0 ≠ y i := by
    intro i
    fin_cases i
    · exact ho.1
    exact ho.2
  have h₀ : Tendsto (fun i => position (a i) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun i => ?_
    funext j
    simp [position]
  have hn := he.fixed (x := w) (z := fun _ => 0) (Heat.Sign.neutral 1) hi hv hk hw h₀ j
  simp only [w,pair_charge] at hn
  have hb := (hk.eventually (Reheat.eventually_band hT ht.le h.strict.tendsto_atTop)).mono
    fun _ hi => Length.in_band hi
  have hl := Insertion.limit_comp h.heated hk
  have hden : Tendsto (fun i => Heat.Layer.multiplier h (k i) ^ 2 *
      readCharge (row (Unit.T ν) t (u (k i))) (word (x i))) atTop
        (𝓝 (profile P (Critical.Interaction.radius (d.1-d.2)))) := by
    rw [← Reheat.kernel_radial b.free hS b.nonzero h hT ht.le hz _ (sub_ne_zero.mpr hd)]
    exact Heat.Sign.denominator_moving (n := 0) (x := w) (y := y) (P := P) (a := a)
      (β := fun i => temperature betaChi (Unit.T ν) (u (k i)) t) b.free hS b.nonzero
      ((vanishing_reciprocal h.strict h.pos).comp hk) hb hl hi hw
  have hp := hg.relative.positive _ (radius_pos (sub_ne_zero.mpr hd))
  rw [he.density_eq hd ho]
  refine (hn.div hden hp.ne').congr' ?_
  filter_upwards [hden.eventually_const_lt hp] with i hi'
  exact bond_eq h (k i) (x i) j (pos_of_mul_pos_right hi' (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
