module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Bound
import Mathlib.Tactic.Positivity

/-! The higher potential at one true step. The centered output can
be inserted into a new chain. The uncentered output telescopes to
the original panel coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field

open Filter Finset MeasureTheory NonGaussian Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zeroMean zeroMean_mean zeroMean_decays)
open Actual.Update.Ring (Physical Step input rough rough_nonneg)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k d : ℕ} {δ D : ℝ} {H : Layers A}
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {β : Group3 →* Equiv.Perm A}

def raw (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H : Layers A) : Layers A :=
  increment fun N => potential hc hq N d H

def source (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (z : Letters A) (d : ℕ) (H : Layers A) : Layers A :=
  zeroMean z (raw hc hq d H)

theorem admissible [Nonempty A] (hs : Symmetric β q) (hK : Respects β K)
    (hk : 0 < k) (hf : Decays z k δ D (raw hc hq d H)) (hi : Invariant β H) :
    Admissible β z k δ (D+D) (source hc hq z d H) := by
  have h : Invariant β (raw hc hq d H) :=
    increment_carry (fun s => potential_carry hc hq hK hs hi s d)
  refine ⟨zeroMean_decays hk hf,fun r a x => ?_,zeroMean_mean _ _⟩
  rw [source,zeroMean,h,zeroMean]

theorem result (h : Physical ν η) (m d k : ℕ) (hk : 0 < k) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x), (∀ S x, 0 < entries z S x) →
      ∀ {H : Layers A}, Step ν hc q z η → Decays q (input d k) δ D H →
      Decays z k c C (raw hc hq d H) := by
  obtain ⟨ρ,hρ,hacc⟩ := h m d k hk δ hδ D
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hacc.and (eventually_ge_atTop 1))
  let w (N : ℕ) := rough m d N D*((box m).card*(((N+1:ℕ):ℝ)*D))
  have hw (j : ℕ) : 0 ≤ w j := mul_nonneg (rough_nonneg _ _ _ hD) (by positivity)
  obtain ⟨C,hC,hb⟩ := decay hρ R hw
  refine ⟨ρ/2,by positivity,C,hC,?_⟩
  intro A _ _ _ _ q z K hc hq hz H hs hf
  refine hb hk (Ring.potential_price hc hq hz hs.homogeneous hs.push hk hδ hD hf) ?_
  intro j hj
  have ha := (hR j hj).1 hc hq hz hs hf
  have he := (hR j hj).2
  exact (Ring.moment_iff hz hk _).mp (ha (j+1) (Nat.le_succ _) (by omega)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field
end
