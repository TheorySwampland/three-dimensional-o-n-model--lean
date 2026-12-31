module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Support
import Mathlib.Tactic.Positivity

/-! Mixed differences between opposite faces in a tilted trial. The
hard density estimate is only applied to a function of the spins.
The letter likelihood is controlled pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory

open Carrier.Contact (rate)
open Real (exp log)
open Finset

def volume (R : ℕ) := (R+1)^3

def weight (B k : ℕ) (κ C : ℝ) (R : ℕ) :=
  (1+4*((1+(R:ℝ))^3*|log κ|))^k *
    (2^k*(1+exp C * rate B (k*volume R*2)^k))

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L n k R N B : ℕ} {C κ : ℝ} {ν : ProbabilityMeasure Ω}
    {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ] {P : Sensor A 0 L}
    {a b : Site} {j : Fin 3}

def face (P : Sensor A 0 L) (a b : Site) (j : Fin 3) (q : Word A N × Ω) : ℝ :=
  mixedLoad P (Carrier.extend q.1) (cells a b) (slab a b j (a j)) (slab a b j (b j)) q.2

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem face_free (hR : b j - a j = R) (hr : 2 ≤ R) (hN : cells a b ⊆ box N)
    (q : Word A N × Ω) :
    mixedFree P q.1 (cells a b) (slab a b j (a j)) (slab a b j (b j)) q.2 = face P a b j q := by
  have hd : Disjoint (slab a b j (a j)) (slab a b j (b j)) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  have he := mixed_load P (Carrier.extend q.1) hN hd q.2
  rwa [restrict_extend] at he

theorem face_measurable (hR : b j - a j = R) (hr : 2 ≤ R) (hN : cells a b ⊆ box N) :
    Measurable (face (N := N) P a b j) := by
  simp_rw [show face (N := N) P a b j = _ from funext fun q => (face_free (P := P) hR hr hN q).symm]
  exact measurable_from_prod_countable_right fun y => measurable_mixedFree ..

theorem face_moment (hk : 1 ≤ k)
    (hκ : 0 < κ) (hP : Carrier.Floor P κ) (hκ' : κ ≤ 1)
    (hw : Density ν μ L (n+1) (exp (volume R*C)))
    (hs : ∀ l : ℕ, 1 ≤ l → Spread ν l (rate B l ^ l))
    (hR : b j - a j = R) (hr : 2 ≤ R) (hb : ∀ i, b i - a i ≤ R)
    (hN : cells a b ⊆ box N) (hn : cells a b ⊆ box n) :
    Integrable (fun q => (1+|face P a b j q|)^k) μ ∧
      (∫ q, (1+|face P a b j q|)^k ∂μ) ≤ weight B k κ C R := by
  let T := cells a b
  let K := slab a b j (a j)
  let J := slab a b j (b j)
  let F := mixed (region 0 L T) (region 0 L K) (region 0 L J)
  have hm : Measurable F := measurable_mixed ..
  obtain ⟨M,hM⟩ := mixed_bounded (region 0 L T) (region 0 L K) (region 0 L J)
  have hv : 0 < volume R := by unfold volume; positivity
  have ht : (∫ q, |F q.2|^k ∂μ) ≤ exp C * rate B (k*volume R*2)^k := by
    refine transfer hv ⟨hm,M,hM⟩ (local_mixed L hn K J) hw ?_
    exact hs _ (Nat.one_le_iff_ne_zero.mpr (by positivity)) L 0 a b j
      (by omega) (fun i => (hb i).trans hR.ge)
  have hd : Disjoint K J := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  have hu (q : Word A N × Ω) : |face P a b j q - F q.2| ≤ 4*((1+(R:ℝ))^3 * |log κ|) := by
    rw [← face_free hR hr hN]
    exact (mixed_letters (T := T) hκ hP hκ' q.1 hd q.2).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (slab_card hb) (abs_nonneg _))
        (by norm_num))
  have hg := power_shift (face_measurable hR hr hN) (hm.comp measurable_snd)
    (fun q => hM q.2) (by positivity : 0 ≤ 4*((1+(R:ℝ))^3 * |log κ|)) hu ht
  rwa [abs_of_nonneg (by unfold rate; positivity : 0 ≤ exp C * rate B (k*volume R*2)^k)] at hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
