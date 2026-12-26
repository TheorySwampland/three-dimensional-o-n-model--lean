module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Tower.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Point.Total

/-! Charge a crossed cumulant on the two sides of its original plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

open Cumulant.Model (Input startDress)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open Merge (scale width errors weightCap)

variable [Fintype ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a b : Fin N} {β C Z : ℝ}
  {hm : ∀ z, MeasurePreserving (Model.move z) ν.toMeasure ν.toMeasure}

open Cumulant.Count (fullPrice)
variable {d g : ℕ} {p : ℤ}

def sidePrice (W : ℝ) (x : ι → Site) (A : Finset ι) :=
  fullPrice W (fun i : ↥A => x i) * fullPrice W (fun i : ↥(Aᶜ) => x i)

theorem side_nonneg : 0 ≤ sidePrice W x A := by unfold sidePrice fullPrice; positivity

theorem Range.bound (h : Range P W X J) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hp : P.Fits) (hsmall : P.Small) (I : Input β a b ν C P)
    (h₀ : ∀ v, link ν.toMeasure (amp a b v) (amp a b v) ≤ C * P.size 0 ^ 2)
    (hb : (1 + 4 * (P.K:ℝ))^3 * Merge.mass P.K ≤ 1 + P.Λ)
    (hm₂ : 2 ≤ Fintype.card ι) (hd : Fintype.card ι ≤ P.d)
    (hM : 15 ≤ (P.M:ℝ)) (hm' : (Fintype.card ι:ℝ) ≤ P.M) (hρ : P.ρ ≤ 1.0001)
    (hg : ⌊W / P.M⌋₊ ≤ g) (hx : Price.Plane p g x A) (hd' : 0 < d)
    (hc : Marks x P.L (W*step X) d) :
    |Count.kernel a b ν x| ≤ 2 * branch (initial (whole ι)) *
      (Merge.scale P (Fintype.card ι) (fee P X^Fintype.card ι * sidePrice W x A / bonus X^d) *
        Merge.width P (Fintype.card ι) P.J) := by
  have hx' := hx.region hg
  have hf := first_fits hp h.width J
  have he : (first P J W).ε ≤ 1/4 := by norm_num [first]
  have h₁ := hx'.groups hf he h.small
  have hq := side_nonneg (W := W) (x := x) (A := A)
  have ht := zero_lt_one.trans_le (bonus_one h.ratio.le)
  have ha := ht.le.trans h.bonus_ratio
  refine h.kernel h₁ hr hs hp hsmall I h₀ hb hm₂ hd (by unfold fee; positivity) ?_
  obtain ⟨U,hU⟩ := hc.exists_cross hd'
  obtain ⟨y,hy,hy₁,hy₂⟩ := Price.plane_offset A x W
  have hy' := hx'.align (Price.offset_mono hy h.width) hf he h.small
  have hw := Price.wide_single hy h.width h.small (fun hn => hU.wide hp.L h.width_le hn.1)
  have he' : Merge.price W y ≤ sidePrice W x A := by
    have hh := (Price.closed_of_offset hy (zero_lt_one.trans_le h.width)
      (A := A) (fun i j => (Price.shares_iff i j).mp)).price_le h.width
    rwa [hy₁,hy₂] at hh
  intro t s hs'
  rw [le_div_iff₀ (by positivity)]
  exact (h.history hp hM hm₂ hm' hρ hc hy' hw hs').trans
    (mul_le_mul_of_nonneg_left he' (by unfold fee; positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
