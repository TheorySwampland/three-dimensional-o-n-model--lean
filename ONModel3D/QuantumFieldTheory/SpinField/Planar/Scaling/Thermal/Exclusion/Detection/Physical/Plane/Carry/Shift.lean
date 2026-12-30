module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Displace

/-! The genuine translated experiments in the shrinking-width
filter. Both slots move towards the same plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open scoped Classical Topology

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N} {H : Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ} {δ : ℝ} {L : Filter (ℕ × ι)}

def transported (Y : H.Family C R) (k : Label Γ) (m : ℕ) (t δ : ℝ) (z : ℕ × ι) (a : Γ) :=
  displace (height t (N z.2)) ⌊δ * N z.2⌋₊ (2^m * N z.2) (pairs Y k m z a)

theorem transported_zero (Y : H.Family C R) (k : Label Γ) (m : ℕ) (t δ : ℝ) (z : ℕ × ι) :
    (transported Y k m t δ z 0).X = 1 ∧ (transported Y k m t δ z 0).Y = 1 := by
  apply displace_zero
  let p := H.experiments Y k m z 0
  obtain ⟨h₁,h₂⟩ := ordinary Y k m z
  have he : ∃ q : Pair, q.X = p.Y ∧ q.Y = p.X :=
    ⟨p,h₁.trans h₂.symm,h₂.trans h₁.symm⟩
  change (exchange p).X = 1 ∧ (exchange p).Y = 1
  rw [exchange,dite_eq_left he]
  exact ⟨he.choose_spec.1.trans h₂,he.choose_spec.2.trans h₁⟩

variable (hr : Ready Y k m) (hn : Tendsto N l atTop) (hδ : 0 < δ)
    (hm : 2*δ < Axial.far m) (hl : L ≤ atTop.curry l)

include hr hn hδ hm hl

theorem transported_spec (t : ℝ) (a : Γ) :
    ∀ᶠ z in L,
      let c : ℤ := height t (N z.2)
      let n := ⌊δ * N z.2⌋₊
      let p := pairs Y k m z a
      let q := transported Y k m t δ z a
      q.X = shiftRead (c+n-2*((2^m*N z.2 : ℕ) : ℤ)) p.X ∧
      q.Y = shiftRead (c-n) p.Y ∧
      TwoSites q c n (Positive.radius (Axial.width z.1) (N z.2)) := by
  refine Eventually.filter_mono hl ?_
  filter_upwards [hr.spans hn hδ hm a,Cross.geometry hn hδ hm] with z hz hx
  have hu := hx.2.1
  have hv := hx.1
  unfold Positive.radius at hu
  exact displace_spec hz _ (by unfold Positive.radius; omega)

theorem transported_eq (t : ℝ) (a : Γ) :
    ∀ᶠ z in L,
      let c : ℤ := height t (N z.2)
      let n := ⌊δ * N z.2⌋₊
      (∀ σ, (transported Y k m t δ z a).X σ =
        (pairs Y k m z a).X (shift (Pi.single 2 (c+n-2*(2^m:ℤ)*N z.2)) σ)) ∧
      (∀ σ, (transported Y k m t δ z a).Y σ =
        (pairs Y k m z a).Y (shift (Pi.single 2 (c-n)) σ)) := by
  filter_upwards [transported_spec hr hn hδ hm hl t a] with z hz
  dsimp only at hz ⊢
  rw [hz.1,hz.2.1,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem transported_sides (t : ℝ) (a : Γ) :
    ∀ᶠ z in L, DependsOn (transported Y k m t δ z a).X
      (Stiffness.Markov.upper 2 (height t (N z.2))) ∧
      DependsOn (transported Y k m t δ z a).Y (Stiffness.Markov.lower 2 (height t (N z.2))) :=
  (transported_spec hr hn hδ hm hl t a).mono fun _ hz => hz.2.2.sides

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
