module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Replay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Clear
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Price

/-! The two exceptional excursions are paid on just one bridge each.
The unrestricted mark of the other bridge costs one charge amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Record.Contact (Annulus Leg Table Nearby around clock unit window)
open scoped ENNReal Classical
variable {b : Band} {N i j k : ℕ} {V : Annulus} {x y z : Site}
    {K C A U c η H ε : ℝ}

variable (τ : Band)
local notation "ν" => XY.freeState τ

open Record.Contact (word Admitted outer around_mem disk embed preserve Frame Detected Admissible)
variable {R : ℝ} {B : ℕ}


open Record.Contact (Bad Clear clear nearby_of_admitted region centers region_cover around_dist)
variable {t s δ : ℕ} {L : ℝ}
def exception (V : Annulus) (N j t δ : ℕ) (R L : ℝ)
    (x : Site) :=
  (marked τ N j x).read (fun u => Record.Contact.Nearby V j x u ∧ Bad x t δ R L u)

def coupled (V : Annulus) (N j : ℕ) (S L : ℝ)
    (x y : Site) :=
  (marked τ N j x).joint (marked τ N j y)
    (fun u v => Record.Contact.Nearby V j x u ∧ Record.Contact.Nearby V j y v ∧ Clear x y S L u v)

def accepted (V : Annulus) (N j s δ : ℕ) (R : ℝ)
    (z x y : Site) :=
  (marked τ N j x).joint (marked τ N j y) (Admissible V j s δ R z)

theorem exception_nonneg (V : Annulus) (N j t δ : ℕ) (R L : ℝ) (x : Site) :
    0 ≤ exception τ V N j t δ R L x := Table.read_nonneg ..

theorem pair_price (ho : Occupation τ V U N j) (ht : 20 * (t:ℝ) ≤ V.a * 2^j)
    (hx : x ∈ around z (10*t)) (hy : y ∈ around z (10*t))
    (hd : 10*t ≤ δ) (hs : 4*δ ≤ s) (hl : 4 * (δ:ℝ) < L) (R : ℝ) :
    accepted τ V N j s δ R z x y ≤ coupled τ V N j ((s:ℝ)/4) L x y +
      (exception τ V N j t δ R L x + exception τ V N j t δ R L y) *
        (U * leg τ j) := by
  let P (q : Site) (u : Leg N) := Record.Contact.Nearby V j q u
  let Q (q : Site) (u : Leg N) := P q u ∧ Bad q t δ R L u
  let M := marked τ N j
  let H (u v : Leg N) := (Q x u ∧ P y v) ∨ (P x u ∧ Q y v)
  have hh : accepted τ V N j s δ R z x y ≤ coupled τ V N j ((s:ℝ)/4) L x y +
      (M x).joint (M y) H := by
    refine Table.cover _ _ ?_
    rintro u v ⟨hu,hv,hf⟩
    have ha := nearby_of_admitted hu hx ht
    have hb := nearby_of_admitted hv hy ht
    by_cases he : Bad x t δ R L u
    · exact .inr (.inl ⟨⟨ha,he⟩,hb⟩)
    by_cases hg : Bad y t δ R L v
    · exact .inr (.inr ⟨ha,hb,hg⟩)
    exact .inl ⟨ha,hb,clear hf hx hy hd hs hl he hg⟩
  refine hh.trans (add_le_add_right ?_ _)
  have hf := Table.cover (M x) (M y) (F := H)
    (G := fun u v => Q x u ∧ P y v) (H := fun u v => P x u ∧ Q y v) (fun _ _ h => h)
  rw [Table.product,Table.product] at hf
  refine hf.trans ?_
  rw [add_mul,mul_comm (exception τ V N j t δ R L y)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (ho y) (Table.read_nonneg ..))
    (mul_le_mul_of_nonneg_right (ho x) (Table.read_nonneg ..))

def returns (V : Annulus) (N j : ℕ) (r H : ℝ) :=
  ∑ x ∈ region V j, (marked τ N j x).read (fun u => Record.Contact.Nearby V j x u ∧ Record.Contact.Return x r H u)

/-- Pointwise estimate on the reverse pairing. The error at the
first mark is shared by all choices of the second mark. -/
def Reverse (V : Annulus) (N j : ℕ) (S L ε : ℝ) : Prop :=
  ∃ e : Site → ℝ, (∀ x, 0 ≤ e x) ∧ (∑ x ∈ region V j, e x) ≤ ε * clock ν j ∧
    ∀ x ∈ region V j, ∀ y ∈ region V j, dist y x < L/2 →
      coupled τ V N j S L x y ≤ ε * leg τ j^2 + e x * leg τ j


theorem exception_sum (V : Annulus) (N j t δ : ℕ) (R L : ℝ) :
    (∑ x ∈ region V j, exception τ V N j t δ R L x) ≤
      returns τ V N j (6*δ) (L/2) + returns τ V N j (R + 10*t) δ := by
  rw [returns,returns,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun _ _ => Record.Contact.read_union _ ?_
  rintro u ⟨h,hu|hu⟩
  · exact .inl ⟨h,hu⟩
  exact .inr ⟨h,hu⟩

theorem price (hU : 0 ≤ U)
    (ho : Occupation τ V U N j) (ht : 20 * (t:ℝ) ≤ V.a * 2^j)
    (hj : 10*t ≤ 2^j) (hd : 10*t ≤ δ) (hs : 4*δ ≤ s) (hl : 4 * (δ:ℝ) < L)
    (ha : returns τ V N j (6*δ) (L/2) ≤ ε * clock ν j)
    (hb : returns τ V N j (R+10*t) δ ≤ ε * clock ν j)
    (hr : Reverse τ V N j ((s:ℝ)/4) L ε) :
    ∃ f : Site → ℝ, (∀ x, 0 ≤ f x) ∧ (∑ x ∈ region V j, f x) ≤
      (1+2*U) * ε * clock ν j ∧
      ∀ z ∈ centers V j, ∀ x ∈ around z (10*t), ∀ y ∈ around z (10*t),
        accepted τ V N j s δ R z x y ≤
          ε * leg τ j^2 + (f x + f y) * leg τ j := by
  obtain ⟨e,he,he',h⟩ := hr
  let a := exception τ V N j t δ R L
  have hp (x) : 0 ≤ a x := exception_nonneg ..
  refine ⟨fun x => e x + U * a x,fun x => add_nonneg (he x) (mul_nonneg hU (hp x)),?_,?_⟩
  · have hu : (∑ x ∈ region V j, a x) ≤ ε * clock ν j + ε * clock ν j :=
      (exception_sum ..).trans (add_le_add ha hb)
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add he' (mul_le_mul_of_nonneg_left hu hU)).trans_eq (by ring)
  intro z hz x hx y hy
  have hw : 10*(t:ℝ) ≤ δ := by exact_mod_cast hd
  have hxy : dist y x < L/2 := by
    linarith only [dist_triangle_right y x z,around_dist hx,around_dist hy,hw,hl]
  have hg := h x (region_cover V hz hj hx) y (region_cover V hz hj hy) hxy
  refine (pair_price τ ho ht hx hy hd hs hl R).trans ?_
  unfold a
  linarith only [hg,mul_nonneg (he y) (leg_pos (in_band τ.property).1 j).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
