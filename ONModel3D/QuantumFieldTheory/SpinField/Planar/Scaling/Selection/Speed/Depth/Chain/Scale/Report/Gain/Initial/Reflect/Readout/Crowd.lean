module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Rare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Probability
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sensor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exceptional selection on the reported table has a prescribed high-power cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference Carrier
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p q : Letters A} {K m n R : ℕ} {θ δ s : ℝ} {T : Word A m → ℝ}

omit [Fintype A] [MeasurableSingletonClass A] in
theorem crowd_eq (hr : n+m ≤ R) :
    cylinder (α := fun _ : Site => A) (box R) (crowd p q T θ δ n K s) =
      Clump.crowded (box n) s K (fun i =>
        cylinder (α := fun _ : Site => A) (moveBox i (box m)) (Clump.badAt p q m T θ δ i)) := by
  let f := fun i => cylinder (α := fun _ : Site => A) (moveBox i (box m))
    (Clump.badAt p q m T θ δ i)
  ext w
  have he : trouble p q T θ δ n ((box R).restrict w) = Clump.badSites (box n) f w := by
    unfold trouble badSet Clump.badSites
    apply filter_congr
    intro i hi
    have h : moveBox i (box m) ⊆ box R :=
      fun _ hx => Critical.Cut.box_subset hr (translated_box_mem hi hx)
    change slice i m ((box R).restrict w) ∈ Clump.badWord p q m T θ δ ↔ _
    rw [slice_shift h]
    rfl
  change (¬ Sparse K s (trouble p q T θ δ n ((box R).restrict w))) ↔ _
  rw [he,Sparse,not_not]
  rfl

theorem crowded {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {c D : ℝ} (hc : 0 < c) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ δ > (0:ℝ), ∀ {d : ℝ}, 0 < d → d ≤ δ →
      ∀ {l m n R W K : ℕ} {p q P : Letters A} {S : Sensor A 0 l} {κ ε θ s : ℝ}
        {T : Word A m → ℝ}, Reported ν P S κ ε → Rare P p q T θ d → n+m ≤ R →
        ((box n).card:ℝ) ≤ D*d^(-(1/10:ℝ)) →
        r₀ ≤ combine m l → 2*combine m l ≤ W → (combine m l:ℝ)/W ≤ d^c →
        8*(W:ℝ) < (width l:ℝ)*s →
        chance P (box R) (crowd p q T θ (Real.sqrt d) n K s) ≤ d^((K:ℝ)/20) := by
  obtain ⟨C,hC,r₀,hr₀,δ,hδ,h⟩ := Clump.crowded_enlarged (A := A) hν hc
  obtain ⟨ε,hε,_,hε'⟩ := absorb_power (D*C) (1/20) (-(1/10)+1/6) (by norm_num)

  refine ⟨r₀,hr₀,min δ ε,lt_min hδ hε,?_⟩
  intro d hd hd' l m n R W K p q P S κ ε' θ s T hS hr hw hV h₀ h₁ h₂ h₃
  obtain ⟨hdδ,hdε⟩ := le_min_iff.mp hd'
  have he : (Clump.reading S).draw ν = P := hS.draw
  have hbad := h hd hdδ S W (box n) (Clump.badAt p q m T θ (Real.sqrt d)) s K
    h₀ h₁ h₂ h₃ (by rw [he]; exact fun i _ => hr i)
  rw [he] at hbad
  rw [chance_real,crowd_eq hw]
  refine hbad.trans ?_
  rw [show (K:ℝ)/20 = (1/20:ℝ)*K by ring,Real.rpow_mul_natCast hd.le]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ C*d^(1/6:ℝ))).trans ?_
  refine le_trans ?_ (hε' _ hd hdε)
  rw [Real.rpow_add hd]
  exact le_of_eq (by ring)

omit [MeasurableSingletonClass A] in
theorem crowd_both {d A₀ : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hK : A₀+1 ≤ (K:ℝ)/20)
    (hp : chance p (box R) (crowd p q T θ (Real.sqrt d) n K s) ≤ d^((K:ℝ)/20))
    (hq : chance q (box R) (crowd p q T θ (Real.sqrt d) n K s) ≤ d^((K:ℝ)/20)) :
    both p q (box R) (crowd p q T θ (Real.sqrt d) n K s) ≤ d^A₀ := by
  have h := Real.rpow_le_rpow_of_exponent_ge hd (hd'.trans (by norm_num)) hK
  rw [Real.rpow_add hd,Real.rpow_one] at h
  refine (add_le_add (hp.trans h) (hq.trans h)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hd' (Real.rpow_nonneg hd.le A₀)]

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
