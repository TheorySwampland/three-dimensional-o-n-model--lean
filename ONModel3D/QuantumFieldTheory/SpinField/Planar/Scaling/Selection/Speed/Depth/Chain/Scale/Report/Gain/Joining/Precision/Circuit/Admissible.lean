module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Limit

/-! The corrected domain is closed in every fixed cell and its normalized cost keeps the decay factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic.Report (zone)
open Cluster (Scheme)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open Recovery.Letter (Word)
open Parent (Entries Length)
open Turn
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q R Z K₁ T : ℝ}
    {η : Wide} {m a : ℕ} (g : Scheme F u r H δ m a) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (pad : A) (x : Bundle.Pair F u r)
    (M : Finset Site) (P : Site → Word A m → Law A) {S S' : Finset (Finset Site)}

open Precision.Count (Connected)
open Acceleration.Support (Space)
open Filter
open scoped Topology

variable {ι : Type} {f : Filter ι} {G ε : ℝ} (cap : Experiment.Capacity hc J ε G)
    {N : ℕ} {Y : Finset Site} {M₀ : ℕ → Finset Site} {E : ℕ → Finset (Finset Site)}

variable (q : ℝ) (base : Source A F (r*(1/2+δ)) r H)
    (xs : ℕ → Bundle.Pair F u r)
    (v : ℕ → Entries A F (r*(1/2+δ)) r)

variable {d' : ι → Entries A F (r*(1/2+δ)) r}
    (hd : Tendsto d' f (𝓝 d))

theorem plane_disconnected (hn : ¬ Connected H Y) :
    plane g l y p d pad x P q Y = 0 := by
  have h₁ : Y.card ≠ 1 := by
    intro h₁
    obtain ⟨z,rfl⟩ := card_eq_one.mp h₁
    exact hn (Register.singleton_connected g.nonneg _)
  have h₀ : Draw.choices m H (catalogue m H Y) Y = ∅ := by
    exact eq_empty_of_forall_notMem fun e he => by
      obtain ⟨_,hc,hy⟩ := Draw.mem_choices.mp he
      exact hn (hy ▸ hc.2)
  rw [plane,step,next,Parent.linear_zero g l y p _ pad _ h₁,h₀,sum_empty,add_zero]

include hd in
theorem safe_limit [f.NeBot] (hs : ∀ᶠ j in f, Safe l h m ε (d' j)) :
    Safe l h m ε d := by
  intro z i
  have hi := tendsto_pi_nhds.mp (inputs_limit (h := h) l d hd m z) i
  exact le_of_tendsto (tendsto_finsetSum _ fun a _ => (tendsto_pi_nhds.mp hi a).norm)
    (hs.mono fun _ hj => hj z i)

include hd in
theorem normalized_limit [f.NeBot] {D : ι → Finset (Finset Site)}
    (hs : ∀ᶠ j in f, Fast.On q (D j) (d' j) Z)
    (hm : ∀ᶠ j in f, ({0} : Finset Site) ∈ D j) :
    Activity.size (Parent.normalize l h ∘ Parent.cell d 0) ≤ l.up.cost η * Z := by
  have ht := cell_limit d hd 0
  have hv : Activity.size (Parent.cell d 0) ≤ Z := by
    refine le_of_tendsto (tendsto_finsetSum _ fun a _ => (tendsto_pi_nhds.mp ht a).norm) ?_
    filter_upwards [hs,hm] with j hj hm
    exact Parent.cell_le (d' j) 0 hj hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (zero_le_one.trans (l.up.cost_one η)))
  unfold Activity.size
  rw [mul_sum]
  exact sum_le_sum fun _ _ => (Parent.normalize l h).le_of_opNorm_le
    (Parent.normalize_norm l h) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
