module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Forcing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Window
import Mathlib.Tactic.Positivity

/-! On the actual realized interval, close the small-test price
by induction on the degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Jet (Series Fields Laws Solvers forcing input following)
open Filter Finset Reference NonGaussian
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}


variable {ε : ℝ}

theorem prices (h : Series l R β hc hκ hq hh D hN hs u w r Y F)
    (hν : IsFreeBoundaryState betaChi ν) (ho : (0:Site) ∉ K.cell) (hm : 0 < m)
    (hε : ε ≤ (Reverse.charge hν).choose) (hε' : ε ≤ (Reverse.space hν).choose)
    (hw : Interior.Windows l ν hc q κ ε (Reverse.charge hν).choose_spec.2.choose R)
    (hl : ∀ᶠ s in l, 4 ≤ S s ∧ 2*R s ≤ S s ∧ exp (2*R s) ≤ 1+(S s:ℝ))
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)
    (n : ℕ) :
    Strong l R (fun s => 2*R s+1) q (fun s x i => F s x n i) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ht' := ht.mono fun _ h i hi => (h i hi).push
    have h₀ := forcing_strong hκ hq (Y := Y) hr ht
      (fun j _ => (h.stage j).tame h.built) ih
    have h₁ := (Strong.average (X := X) (S := S) (q := following q)
      (fun s i => positive (hq s (i+1)) hκ)).read ((h.stage n).tame h.built)
        hr ht (fun s i => positive (hq s i) hκ) (fun s i => positive (hq s (i+1)) hκ) 1
    have h₂ : Strong l R (fun s => 2*R s) q (cause hc hκ hq Y F n) := h₀.add h₁
    obtain ⟨u,h₂⟩ := h₂
    refine ⟨u+2,fun t => ?_⟩
    obtain ⟨k,d,hk,h₂⟩ := h₂ (t+2)
    obtain ⟨ω,hω,hp⟩ := transport hν hε hε' k d t u hk
    refine ⟨2*k,d+1,by omega,fun γ hγ => ?_⟩
    obtain ⟨g,hg,hg'⟩ := exists_between (lt_min hγ hω)
    obtain ⟨C,hC,hp⟩ := hp g ⟨hg,(lt_min_iff.mp hg').2⟩
    obtain ⟨B,hB,h₂⟩ := h₂ g hg
    refine ⟨C*B,by positivity,?_⟩
    filter_upwards [h₂,hw,hl,ht',dynamics h n ht'] with s gs ws ls ts ds x hx i hi
    have hi' : i ≤ 2*R s := Nat.le_of_lt_succ hi
    rw [(ds x hx).2 i hi']
    have hs' := hp (n := 2*R s) (o := R s) (s := S s) (q := q s)
      (G := cause hc hκ hq Y F n s x) hc hκ (hq s) ho hm
      (fun j hj => (ws j (2*R s-j) (by omega)).initial)
      ts ls.2.1 ls.1 (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using ls.2.2)
      hB.le (fun j hj => ⟨gs x hx j hj,(ds x hx).1 j hj⟩) i hi'
    exact hs'.mono (mul_nonneg (mul_pos hC hB).le (discount_pos _ _).le) le_rfl le_rfl le_rfl
      (mul_le_mul_of_nonneg_left (Jet.tilt (lt_min_iff.mp hg').1.le _) (mul_pos hC hB).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
