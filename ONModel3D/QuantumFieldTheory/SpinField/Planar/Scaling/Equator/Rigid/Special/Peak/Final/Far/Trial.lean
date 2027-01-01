module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All wall and analytic thresholds are uniform before a growing interval of curvatures is sampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open Source.Lattice (Units scalePrice stretch lengthCost sourcePrice fieldCost chartDecay)
open Equator.Quiet.Profile.Insertion (cut cut_mem Edge)
variable {c y p₀ : Point 2} {σ m : ℝ}

open Equator.Quiet.Profile.Transport
variable {S₀ : Schedule ν B} {n k₀ : ℕ} {W₀ : Lattice.Window}
    {B₀ C₀ D₀ R₀ E : ℝ}

open scoped Topology
variable {v₁ : Ultrafilter ℕ} {G : ℕ → Frame} {w₁ : ℕ → Lattice.Window}
    {m₁ q₁ a₁ : ℕ → ℝ} {g₁ : Primitive.Control}

def ReferenceBound (F : Frame) (M a ε D : ℝ) :=
  ∀ r : ℝ, |r| ≤ M/2 → |F.coefficient 1 r| ≤ D*a*exp ((ε/8)*|r|)

set_option maxHeartbeats 1100000 in
theorem trial (h : Sampling.Trial v₁ ν G w₁ a₁ q₁ m₁ g₁ A (2*d))
    (hc : S₀.C = g₁.cost) (hs : Weights S₀ n b A ε J B₀ C₀ D₀)
    (hd : d ∈ Ioc (0:ℝ) (1/32)) (hγ : 0 < s) :
    ∀ᶠ i in v₁, ReferenceBound (G i) (m₁ i) (a₁ i) ε S₀.D →
      Reading (G i) (w₁ i) (exp (d*m₁ i)) (s*m₁ i) (a₁ i) := by
  obtain ⟨T,_,k,hk⟩ := hs.estimate
  have hε := hs.choose.thin.1
  have hi := (h.top.const_mul_atTop hγ)
  have ht := tendsto_exp_atTop.comp (hi.const_mul_atTop (by norm_num : (0:ℝ)<2000))
  have hu := ht.eventually (eventually_ge_atTop (10^8:ℝ))
  have hp := tendsto_rpow_atTop hε
  obtain ⟨R₀,h₀⟩ := eventually_atTop.mp hk
  filter_upwards [prepare h hc hs.choose.positive n k J T,h.watch hε,h.primitive,h.top.eventually_ge_atTop 0,
    hi.eventually_ge_atTop 1,(tendsto_exp_atTop.comp (h.top.const_mul_atTop hd.1)).eventually_ge_atTop 18,
    h.cutoff.eventually_ge_atTop 1,hu,ht.eventually_ge_atTop R₀,
    (hp.comp ht).eventually_ge_atTop (g₁.cost*10^33)] with i hf hw hg hm hi' hl hu' hr hR hb
  intro hD
  have hv := (h.setup.state i)
  have hν : IsFreeBoundaryState betaChi (G i).ν := by rw [hv]; exact h.setup.free
  have hp' : scalePrice (G i).ν B₀ := by rw [hv]; exact hs.price.field
  have hρ := hf.1.prepared.smooth
  have h₁ : 1 ≤ (G i).ρ*exp (G i).t := by
    have h₂ : 1 ≤ S₀.P.size := (le_max_left ..).trans (le_max_left ..)
    exact (show (1:ℝ) ≤ S₀.P.size by exact_mod_cast h₂).trans hf.1.prepared.fine
  refine Far.read hν ⟨hρ,hf.1.fine.trans (by norm_num)⟩ (hg.reading 1 ⟨exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg g₁.rate.le hm)),one_le_exp (mul_nonneg g₁.rate.le hm)⟩).bounded hp' h₁
    hf.1.slice.size hi' hd.2 hm hl (h.outer i) hu' ?_
  intro R hmem hlog hscale t ht' σ hσ c hcc y hy z hz
  have hr' := le_trans hr hmem.1
  have hp'' : 0 < exp (2000*(s*m₁ i)) := exp_pos _
  have hb' := le_trans hb (rpow_le_rpow hp''.le hmem.1 hε.le)
  obtain ⟨hh,hh'⟩ := hw R ⟨le_trans (by norm_num) hr',hmem.2⟩ hr' hb'
  exact h₀ R (le_trans hR hmem.1) hv hf hh hz hh' hy hcc (Far.units hi' ht' hσ)
    ht'.1 hu' hscale hlog hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
