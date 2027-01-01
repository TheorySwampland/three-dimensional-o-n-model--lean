module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Combine

/-! A common geometric scale gives layouts for all translated products. Real averaging needs only one initial witness of fit. -/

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

structure GridLaw (F : Network.Flow.Frame κ) (e : ℝ) : Prop where
  pos : 0 < e
  small : e ≤ 1
  period : ∃ p : ℤ, e = F.period^p

theorem GridLaw.pitch_of (hp : ∃ p : ℤ, (width m:ℝ) = F.period^p) (d : ℕ) :
    GridLaw F (pitch m d) :=
  ⟨pitch_pos m d,pitch_small m d,pitch_period d hp⟩

theorem GridLaw.scale (h : GridLaw F e) {a : Spacing} (ha : a.val ≤ 1)
    (hp : ∃ p : ℤ, a.val = F.period^p) : GridLaw F (a.val*e) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨r,hr⟩ := h.period
  exact ⟨mul_pos a.property h.pos,(mul_le_of_le_one_left h.pos.le ha).trans h.small,
    p+r,by rw [hp,hr,zpow_add₀ F.period_pos.ne']⟩

theorem Displays.average {I : Type} [Fintype I] [Nonempty I] (w : I → ℝ)
    (b : I → (Site → J) → Jet ℂ n) (v : I → Values n (Mass F u))
    (hb : ∀ i, Displays η hA hq U P e X (b i) (v i))
    (hf : ∀ z, f z = ∑ i, w i • b i z) :
    Displays η hA hq U P e X f (∑ i, w i • v i) := by
  obtain ⟨A,_,ha,_⟩ := hb (Classical.arbitrary I)
  exact Displays.sum w b v hb hf ⟨A,ha⟩

variable {Q : Probes n F v}
    (p : Full.Chart η P R) (g₀ : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    (hq₀ : 0 < q) (hv : v < 1/2)
    {A : Layout F v u k} {Y : Fin k → Finset Site} {c₀ : Fin k → ℝ}
    {s₀ : Fin k → Site}

include p g₀ hr hq₀ in
theorem Displays.stack (hd : GridLaw F e)
    (hc : ∀ i, A.center i = e • embed (s₀ i)) (hs : ∀ i, (A.scale i).val * c₀ i = e)
    (he : UnionOf s₀ Y X)
    (b : Fin k → (Site → J) → Jet ℂ n) (w : Fin k → Values n (Mass F v))
    (hw : ∀ i, Displays η hA hq U Q (c₀ i) (Y i) (b i) (w i))
    (hf : ∀ z, f z = ∏ i, b i (fun j => z (s₀ i + j))) :
    Displays η hA hq U P e X f (multiply n (A.product η hA hv) w) := by
  have hm := contained_join hc hs (fun i => (hw i).contained) he
  obtain ⟨C,hc'⟩ := grid_layout F hq hd.pos hd.small hd.period hm
  exact Displays.product p g₀ hr hq₀ hv hd.pos hc hs he hc' b w hw hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
