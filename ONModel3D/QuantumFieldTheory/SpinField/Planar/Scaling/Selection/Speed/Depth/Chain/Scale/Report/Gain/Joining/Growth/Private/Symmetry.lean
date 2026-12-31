module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Transit

/-! Finite microscopic symmetries pass through each fixed cylinder before
the limiting channel is applied. Both positions and letters move. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Carrier.Balance.Track B ρ J b G}
    {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {q : ℕ → Letters B} {hq : ∀ j S y, 0 < entries (q j) S y}
    {H : ℕ → Word B m → Law B} {s : List (Stage (Word B m × U))}
    {u : ∀ j, ℕ → (E₀ j).State → Site → U}

open Meet.Terminal (rule)
open Recovery.Letter.Restart.Symmetry (Group3)
open Joining.Projection (common)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {β : Group3 →* Equiv.Perm B} {K : Channel (width m) B} {hc : Meet.Mixing.Interior K}
    {M : ℕ} {D₀ κ δ : ℝ} {c : Calibration.Series β hc M D₀}

open MeasureTheory
open Recovery.Letter.Restart.Symmetry (site)
open Carrier.Spin (carryWord)
open Meet.Restart.Layer (relabel)
open Meet.Restart.Tagged.Omit (relabel_entry measurable_relabel invariant_draw)

variable {o : ∀ z, Frame (E₀ z) (Word B m) U 0}
    {p : Letters (Word B m)} {hp : Trace.Strict p}

def Equivariant (β : Group3 →* Equiv.Perm B) (l : Filter ι)
    (o : ∀ z, Frame (E₀ z) (Word B m) U 0) : Prop :=
  ∀ (a : Group3) (S : Finset Site), ∀ᶠ j in l, ∃ σ : Equiv.Perm (E₀ j).State,
    (∀ f : (E₀ j).State → ℝ, (∀ w, f w ∈ Set.Icc 0 1) →
      (∀ x y, Earlier (E₀ j).book (o j).time x y → f x = f y) →
      (∑ w, (E₀ j).mass w * f (σ w)) = ∑ w, (E₀ j).mass w * f w) ∧
    ∀ w z, z ∈ S → (o j).input w (site a.1 z) = carryWord β a m ((o j).input (σ w) z)

namespace First

variable (h : First l E₀ o t hp)

include h in
theorem cylinder (S : Finset Site) (g : (↥S → Word B m) → ℝ)
    (hg : ∀ x, g x ∈ Set.Icc 0 1) :
    Tendsto (fun j => ∑ w, (E₀ j).mass w * g (S.restrict ((o j).input w))) l
      (𝓝 (∑ x, entries p S x * g x)) := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box S).exists
  rw [← Trace.entries_project p hN g]
  exact h.law N (g ∘ Meet.Reading.project hN) (fun _ => hg _)

include h in
theorem invariant [l.NeBot] (ha : Equivariant β l o) (a : Group3) :
    p.map (relabel (site a.1) (carryWord β a m)) = p := by
  apply entries_injective
  funext S y
  rw [relabel_entry]
  let u := site a.1
  let v := carryWord β a m
  let T := S.map u.toEmbedding
  let e := S.equivMap u.toEmbedding
  let z := v ∘ y ∘ e.symm
  have h₁ := h.cylinder T (fun x => if x = z then 1 else 0) (by intro x; split <;> simp)
  have h₂ := h.cylinder S (fun x => if x = y then 1 else 0) (by intro x; split <;> simp)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at h₁ h₂
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [ha a S] with j hj
  obtain ⟨σ,hm,he⟩ := hj
  have hm' := hm (fun w => if S.restrict ((o j).input w) = y then 1 else 0)
    (by intro w; split <;> simp) (fun x y he => by rw [(o j).past x y he])
  simp only [mul_ite,mul_one,mul_zero] at hm'
  rw [← hm']
  refine sum_congr rfl fun w _ => ?_
  have hiff : S.restrict ((o j).input (σ w)) = y ↔ T.restrict ((o j).input w) = z := by
    constructor
    · intro hx
      funext k
      obtain ⟨i,rfl⟩ := e.surjective k
      change (o j).input w (site a.1 i.val) = v (y (e.symm (e i)))
      rw [e.symm_apply_apply,he w i.val i.property]
      exact congrArg v (congrFun hx i)
    intro hx
    funext i
    have hv : (o j).input w (site a.1 i.val) = v (y (e.symm (e i))) := congrFun hx (e i)
    rw [e.symm_apply_apply,he w i.val i.property] at hv
    exact v.injective hv
  simp only [hiff]

include h in
theorem symmetric [l.NeBot] (ha : Equivariant β l o) (hk : ρ.kernel = rule hc 0)
    (hb : Tier.Respects β K) (hv : entries (q 0) = Trace.outputTable p ρ.kernel) :
    Tier.Symmetric β (q 0) := by
  have he : q 0 = (Trace.kernelSensor ρ.kernel).draw p :=
    entries_injective (hv.trans (Trace.linked ρ.kernel p).output.symm)
  rw [he]
  intro a
  refine invariant_draw (Trace.kernelSensor ρ.kernel)
    (T := relabel (site a.1) (carryWord β a m))
    ⟨measurable_relabel _ _,congrArg ProbabilityMeasure.toMeasure (h.invariant ha a)⟩ ?_
  intro x i y
  rw [hk]
  exact Calibration.equivariant_rule hc hb a (x (site a.1 i)) y

end First

omit [Nonempty B] in
theorem symmetric (c : Calibration.Series β hc M D₀)
    (hs : ∀ i, (c.channel i).push (q i) = q (i+1))
    (hy : Tier.Symmetric β (q 0)) : ∀ i, Tier.Symmetric β (q i) := by
  intro i
  induction i with
  | zero => exact hy
  | succ i ih =>
    rw [← hs i]
    intro a
    exact Meet.Restart.Tagged.Omit.invariant_iterate (K := c.channel i)
      (c.respects i a) (ih a) 1

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
