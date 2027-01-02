module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.ValueAt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Location

/-! Compare shell densities at every insertion point, with the same real parameter for the word and its velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (column matrix sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
local notation "R" => raw F o η x
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {W : Values} (S : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (hp : G.protect = F.protect)
    {K u r b : ℝ} {X : Finset Site}
    (h : Ample G T K) (hs : Start.Contact.Setup G T u)
local notation "V" => column e S v
local notation "D" => matrix e S
local notation "L" => sampled (shrink S) η x
open Transfer.Shell (Root integrand location word density root domain)
variable (ha : Ample F T F.bound) (hf : Fit F) (ht : Slot.Placement F (1/3))
local notation "J" => (fun τ => integrand G T (R τ) (R τ) (V τ) (D τ) (L τ))

omit [Fintype κ] [DiscreteMeasurableSpace κ] [MeasurableSpace κ] in
theorem same_husk (h₁ : G.period = F.period) (h₂ : G.long = F.long) (U : Tuning κ) :
    G.shells U = F.shells U ∧ G.husk U = F.husk U ∧ G.around = F.around := by
  cases F
  cases G
  dsimp only at h₁ h₂
  subst_vars
  exact ⟨rfl,rfl,rfl⟩

include hp h hs ha hf ht in
theorem shell_point :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ {X : Finset Site} {p : Root}, Carrier G u r X p.2.2 →
      IsPoint p.2.2 p.2.1 → ∀ n (z : Point 2),
        let w := F.husk T (Transfer.Shell.root p,n)
        J τ ((p,n),z) = ∑ i, v τ i *
          (F.grain T.fine (F.husk T) (F.shells T) (((Transfer.Shell.root p,n),i),z) *
            S.density.form (R τ) (w,F.around T.fine w z,i)) := by
  obtain ⟨hz,hw,he⟩ := same_husk e.period e.long T
  filter_upwards [Physical.density e S v hp] with τ hτ X p hx hm n z
  intro w
  rw [integrand]
  by_cases hy : ((p,n),z) ∈ domain G T
  · have hq := Transfer.Shell.input h hs hx hm hy
    rw [hτ _ (Physical.sound ha hf ht e.period e.long hp hq),mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hd : density G T ((p,n),z) =
        F.grain T.fine (F.husk T) (F.shells T) (((Transfer.Shell.root p,n),i),z) := by
      rw [density,Frame.grain,Set.indicator_of_mem hy,
        Set.indicator_of_mem (show ((Transfer.Shell.root p,n),z) ∈ F.shells T from by rw [← hz]; exact hy)]
      simp only [location,word,hw,he]
    rw [hd,mul_left_comm]
    simp only [location,word,hw,he,w]
  have hz' : ((Transfer.Shell.root p,n),z) ∉ F.shells T := by rw [← hz]; exact hy
  simp only [density,Set.indicator_of_notMem hy,Frame.grain,Set.indicator_of_notMem hz',
    zero_mul,mul_zero,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
