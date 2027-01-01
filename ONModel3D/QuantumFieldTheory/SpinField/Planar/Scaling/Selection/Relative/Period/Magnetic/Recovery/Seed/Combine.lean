module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Display

/-! Graph displays are stable under real superposition and under placing translated disjoint families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {hA : 1 ≤ F.protect} {hq : q < 1/2} {U : Values n (J → Mass F q)}
    {e : ℝ} {f g : (Site → J) → Jet ℂ n} {x y : Values n (Mass F u)}
    {C : Layout F q u X.card}

theorem Displays.sum {I : Type} [Fintype I] (w : I → ℝ)
    (b : I → (Site → J) → Jet ℂ n) (v : I → Values n (Mass F u))
    (hb : ∀ i, Displays η hA hq U P e X (b i) (v i))
    (hf : ∀ z, f z = ∑ i, w i • b i z)
    (hp : ∃ C : Layout F q u X.card, OnGrid X C e) :
    Displays η hA hq U P e X f (∑ i, w i • v i) := by
  choose A a hg ht hz using hb
  obtain ⟨C,hc⟩ := hp
  have he (i : I) : A i = C := by
    have h₁ : (A i).center = C.center := funext fun j => ((hg i).center j).trans (hc.center j).symm
    have h₂ : (A i).scale = C.scale :=
      funext fun j => Subtype.ext (((hg i).scale j).trans (hc.scale j).symm)
    cases ha : A i
    cases C
    rw [ha] at h₁ h₂
    cases h₁
    cases h₂
    rfl
  refine ⟨C,fun t => ∑ i, w i • a i t,hc,fun t => ?_,?_⟩
  · simp only [ht,hf]
  rw [mem_kernel]
  intro O ho
  rw [pair_sub,sub_eq_zero]
  exact superpose hA hq U univ w a _ (fun _ => rfl) v fun i _ =>
    equal_tests (by rw [← he i]; exact hz i) ho

variable {Q : Probes n F v}
    (p : Full.Chart η P R) (g₀ : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    (hq₀ : 0 < q) (hv : v < 1/2)
    {A : Layout F v u k} {Y : Fin k → Finset Site} {c₀ : Fin k → ℝ}
    {s₀ : Fin k → Site}

include p g₀ hr hq₀ in
theorem Displays.product (hd : 0 < e)
    (hc : ∀ i, A.center i = e • embed (s₀ i)) (hs : ∀ i, (A.scale i).val * c₀ i = e)
    (he : UnionOf s₀ Y X) (hC : OnGrid X C e)
    (b : Fin k → (Site → J) → Jet ℂ n) (w : Fin k → Values n (Mass F v))
    (hw : ∀ i, Displays η hA hq U Q (c₀ i) (Y i) (b i) (w i))
    (hf : ∀ z, f z = ∏ i, b i (fun j => z (s₀ i + j))) :
    Displays η hA hq U P e X f (multiply n (A.product η hA hv) w) := by
  choose B a hg ht hz using hw
  have h : Frames (Y := Y) A B s₀ c₀ e := ⟨hc,hs,hg⟩
  refine ⟨C,fun z => ∏ i, a i (shiftedWord he z i),hC,fun z => ?_,?_⟩
  · rw [hf]
    exact prod_congr rfl fun i _ => ht i (fun j => z (s₀ i + j))
  rw [mem_kernel]
  intro O ho
  rw [pair_sub,sub_eq_zero,← tiled h hd hq₀ he hC p hr hA hq hv ho U a]
  exact equal_tests (Local.Level.replaceAll g₀ p hr A hA hv hz) ho


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
