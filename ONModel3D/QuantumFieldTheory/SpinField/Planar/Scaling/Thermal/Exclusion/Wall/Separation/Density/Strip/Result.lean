module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The wall-discard argument only needs physical radial pairings at
distinct times. The exterior cap prices already used for the shell
suffice to remove this time restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field.Radial (System)
open Uniqueness.Rank.Radial.Wall.Read (space gain)
open Equator.Rigid (normalizedKernel)
open Strip (HalfPrice TimedRepresents half_power)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {ι : Type} {l : Filter ι} {j : ι → ℕ} {d : ℕ}
    {P : ι → Pair} {i k : Fin 3} {n r b : ι → ℕ} {x y : ι → Site} {B Δ : ℝ}
    {M : System Q Δ}

def OnTimed (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (d : ℕ) (k : Fin 3) (P : ι → Pair) (b : ι → ℕ) (M : System Q Δ) : Prop :=
  ∀ s z : ι → ℕ, (∀ᶠ w in l, |(s w:ℤ)-z w| ≤ b w) →
    ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l →
      ∃ (ρ : Spacing) (ξ : space Q Δ) (e : Fin 3) (a w : ℝ),
        (d:ℝ)*ρ.val ≤ 2 ∧ 0 < w ∧
          TimedRepresents (K := normalizedKernel Q) (Δ := Δ) h U j (Chart.exterior d)
            (fun t => cluster k (P t) (s t) (z t)) e a w 0 ρ (gain Q) M.regular.products ξ

theorem OnTimed.radial (ht : OnTimed h l j d k P b M)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hik : i ≠ k) (hB : 0 < B) (hr : Tendsto r l atTop)
    (hl : ∀ᶠ w in l, Loaded i (left (n w)) (gap (n w)) (x w) (y w) (r w) B (P w))
    (hfit : ∀ᶠ w in l, Shell.Fits (u (j w)/d) (r w) (b w) (x w) (y w)) :
    OnRadial h l j d k P b M := by
  intro s z hsz U hU
  obtain ⟨ρ,ξ,e,a,w,hρ,hw,hrep⟩ := ht s z hsz U hU
  obtain ⟨C,hC,hp⟩ := price Current.bounded_twist 2 hB
  have hgate (t : ι) : left (n t) ≤ (gap (n t):ℤ) := by
    unfold left
    omega
  have hpay : HalfPrice h U j d (gain Q) C (fun t => cluster k (P t) (s t) (z t)) := by
    intro v q f hf hs m
    filter_upwards [hU hl,hU hfit,hU hsz,
      (hr.mono_left hU).eventually hp,(hr.mono_left hU).eventually (eventually_gt_atTop 0)]
      with t ht₁ ht₂ ht₃ ht₄ ht₅
    exact half_power (h := h) (m := j t) (d := d) (c := gain Q)
      hS ht₁ hik (hgate t) ht₅ ht₄ hC.le
      ht₂ ht₃ hf hs m
  exact ⟨ρ,ξ,hρ,hrep.extend hw hpay (fun _ => bounded_cluster ..) (fun _ _ => cluster_nonneg ..)
    M.positive hC.le hν hS (hj.mono_left hU) M.moments M.normalized M.geometry.conformal
    (exterior_outside hρ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
