module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs

/-! The marked sensor tests are priced for any layout with the prescribed parcel and leg sizes. This includes the translated list at the original depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport

open Critical Filter Finset Real Reference TreeJet WordJet NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg_pos)
open Meet.Mixing (mean)
open Survey (shell thickness Index referenceMass)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : State} {m g k : ℕ} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm A} {l : Filter ℕ} {N : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

def Fees {A : Type} [Fintype A] [MeasurableSpace A]
    (K : Channel (width m) A) (g : ℕ) (mark₀ : Fin 2 → A → ℝ)
    (q : ℕ → ℤ → Letters A) (U : ℤ → Expansion ℕ A X)
    (l : Filter ℕ) (N : ℕ → ℕ) : Prop :=
  ∀ k n : ℕ, ∀ η > (0:ℝ), ∃ D ≥ (1:ℝ), ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
    ∀ w, Expense.Record K g j w → ∀ x : X, ‖x‖ ≤ 1 →
      Survey.Paid K (Entry.thin m g j) mark₀ w U s (-(j:ℤ)) (q s (-(j:ℤ))) x k n (D*exp (η*j))

variable (ha : Growth ν α H) (hc : Meet.Mixing.Interior K)
    (hf : Magnet.Correct ν ψ e ξ τ) (hm : 1 < width m) (hg : 8 ≤ g) (hz : 0 < ζ)
    (hs : Exchange.Sensors ν ψ e ξ τ hc (bits β) q l N)
include ha hc hf hm hg hz hs

set_option maxHeartbeats 1800000 in
theorem fees (hu : Exchange.Inputs l N K (bits β) q U) :
    Fees K g mark q U l N := by
  obtain ⟨L₀,hL₀,M,hM,hpair⟩ := Magnet.source_pair ha.free Current.bounded_twist hf hm hg hz 0 K
  intro k n η hη
  obtain ⟨D,hD,hI⟩ := Expense.interval ha hm hc hM hu.production hu.internal hu.respects
    (Expense.Marked.tagged β ζ) hu.baseline hu.consistent hu.base hu.bounded g k n hη
  obtain ⟨d,hd⟩ := eventually_atTop.mp hpair
  refine ⟨D,hD,d+1,?_⟩
  filter_upwards [hs L₀,hI] with s hu' hi j hj w hw x hx
  obtain ⟨h₀,h₁⟩ := mem_Icc.mp hj
  obtain ⟨L,hL,P,_,_,_,hP⟩ := hu' (j-1) (by omega)
  have he := hd j (by omega) P hL hP.admissible hw.parcel
  rw [hP.draw,Nat.sub_add_cancel (show 1 ≤ j by omega)] at he
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hP
  exact hi j h₁ L (hL₀.trans hL) P hP.covariant hP.draw w hw he x hx

omit [Nonempty A] in
set_option maxHeartbeats 1900000 in
theorem scores :
    ∃ D ≥ (1:ℝ), ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s), ∀ w,
      Expense.Record K g j w → Scored K g j w mark (q s (-(j:ℤ))) D := by
  obtain ⟨L₀,hL₀,M,hM,hpair⟩ := Magnet.source_pair ha.free Current.bounded_twist hf hm hg hz 0 K
  obtain ⟨D,hD,d₀,hh⟩ := Density.Residue.uniform ha hc hf hm hg hz hs
  obtain ⟨d,hd⟩ := eventually_atTop.mp hpair
  refine ⟨D,hD,max d₀ (d+1),?_⟩
  filter_upwards [hs L₀,hh] with s hu hi j hj w hw
  obtain ⟨h₀,h₁⟩ := mem_Icc.mp hj
  obtain ⟨L,hL,P,_,_,_,hP⟩ := hu (j-1) (by omega)
  have he := hd j (by omega) P hL hP.admissible hw.parcel
  rw [hP.draw,Nat.sub_add_cancel (show 1 ≤ j by omega)] at he
  refine ⟨Survey.positive_panel K _ mark w _ ?_,hi j (mem_Icc.mpr ⟨by omega,h₁⟩) w hw.parcel⟩
  intro i
  have ht := (leg_pos ha.free _).trans_le (he i)
  exact Real.sqrt_pos.mp (pos_of_mul_pos_right
    (pos_of_mul_pos_left ht (leg_pos ha.free L).le) (zero_le_one.trans hM))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport
end
