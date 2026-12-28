module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Barrier.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Rectangle

/-! Four rectangular tests in the same frame, fixed before the box
limit. The first two tests pay for the guard and the cut. The last
two pay for what remains after both records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Barrier

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Finset
open Window.Pulse.Tube (Box)
open Window.Pulse.Tube.Box (Bound)


variable {U A B Z : Finset Sweep.Site} {S : Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {C d x y l t r P D L : ℝ}

def Test (U : Finset Sweep.Site) (S : Finset Sweep.Site → Finset Sweep.Site → ℝ)
    (ω : Circle × ℂ) (C x y l t d : ℝ) :=
  ∀ {Z A B : Finset Sweep.Site}, Z ⊆ U → A ⊆ U \ Z → B ⊆ U \ Z →
    Disjoint A B → (∀ i ∈ A, InRectangle x y l t (position ω i)) →
    (∀ i ∈ B, Outside x y l t d (position ω i)) →
    info S Z A B ≤ C * (1 + max l t / d)

structure Frame (U : Finset Sweep.Site) (S : Finset Sweep.Site → Finset Sweep.Site → ℝ)
    (ω : Circle × ℂ) (C P D L : ℝ) : Prop where
  guard : Test U S ω C (-4*P) (-2*P) (3*P) (4*P) P
  cut : Test U S ω C (-3*P) (-P) P (2*P) P
  left : Test U S ω C (-2*P) (-P) (2*P-D) (2*P) D
  right : Test U S ω C (-L) (-P) (L-3*P) (2*P) P

section Limit
variable {Λ : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {d₀ : ℝ}

private theorem check (h : Bound Λ R ω C d₀) (hl : 0 ≤ l) (ht : 0 < t)
    (hd : 0 < d) (h₀ : d₀ ≤ d) :
    ∀ᶠ n in atTop, Test (Λ n) (R n) ω C x y l t d := by
  filter_upwards [h x y l t d hl ht.le (ht.trans_le (le_max_right ..)) hd h₀] with n hn
  exact @hn

theorem frame (h : Bound Λ R ω C d₀) (hd : 0 < D) (h₀ : d₀ ≤ D)
    (hp : D ≤ P) (hl : 3*P ≤ L) :
    ∀ᶠ n in atTop, Frame (Λ n) (R n) ω C P D L := by
  have hh := hd.trans_le hp
  have hb := h₀.trans hp
  filter_upwards [check (x := -4*P) (y := -2*P) (l := 3*P) (t := 4*P) h
      (by positivity) (by positivity) hh hb,
    check (x := -3*P) (y := -P) (t := 2*P) h hh.le (by positivity) hh hb,
    check (x := -2*P) (y := -P) (l := 2*P-D) (t := 2*P) h
      (by linarith) (by positivity) hd h₀,
    check (x := -L) (y := -P) (t := 2*P) h (sub_nonneg.mpr hl) (by positivity) hh hb]
    with n hg hc ha he
  exact ⟨hg,hc,ha,he⟩

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Barrier
end
