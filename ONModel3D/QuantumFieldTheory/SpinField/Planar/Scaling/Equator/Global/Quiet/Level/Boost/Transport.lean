module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Frame

/-! Causal transport is used on three pairs of planes. The
intermediate algebra is the original hemisphere joined with the
negative half of the second frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

/-- An inclusion from the causal shadow on another time-zero slice. -/
def Carries (G : Ground H) (U : Motion H) (f : Point → Point) : Prop :=
  ∀ {A B : Set ℂ}, IsOpen A → IsOpen B → (∀ z ∈ A, f (plane z) ∈ develop B) →
    conjugate U (planeNet G.net A) ≤ planeNet G.net B

structure Pair (G : Ground H) (X : H) (u h : ℝ) where
  left : Motion H
  right : Motion H
  fix_left : left X = X
  fix_right : right X = X
  left_out : Carries G left (first u)
  right_out : Carries G right (second u h)
  left_in : Carries G left⁻¹ (boost u)
  right_in : Carries G right⁻¹ (back u h)
  transit : Carries G (left⁻¹*right) (change u h)

def Planes (G : Ground H) (X : H) : Prop :=
  ∀ u h : ℝ, 0 < u → 0 < h → Nonempty (Pair G X u h)

def lower (c a s : ℝ) := box c (a+s) (-s) 0
def upper (c a s : ℝ) := box c (a+s) 0 s
def tip (c a s w : ℝ) := box c (a+s/3) 0 w

theorem carry_inv {f : Point → Point} (p : Carries G U⁻¹ f)
    (ha : IsOpen A) (hb : IsOpen B) (h : ∀ z ∈ A, f (plane z) ∈ develop B) :
    𝓜 A ≤ conjugate U (𝓜 B) := by
  simpa only [inv_inv] using conjugate_le.mp (p ha hb h)

theorem carry_far (q : Lower.Source G τ ℱ) {f : Point → Point} (p : Carries G U⁻¹ f)
    (hb : IsOpen B) (h : ∀ z ∈ B, f (plane z) ∈ develop (far c (a+s))) (l d : ℝ) :
    Apart (conjugate U (𝓜 (box c (a+s) l d))) (𝓜 B) := by
  have hd : Disjoint (box c (a+s) l d) (far c (a+s)) :=
    disjoint_left.mpr fun _ hx hy => hx.1.not_ge (le_of_lt hy)
  exact ((q.planar.locality hd).conjugate U).mono le_rfl
    (carry_inv p hb (far_open _ _) h)

theorem edge_split (q : Lower.Source G τ ℱ) (c a s w : ℝ) :
    𝓜 (below 0 ∪ edge c (a+s/3) w) ≤ join (𝓜 (below 0)) (𝓜 (tip c a s w)) := by
  have ho : IsOpen (below 0) := isOpen_lt Complex.continuous_im continuous_const
  refine q.horizontal.join (t := 0) (ho.union (edge_open _ _ _)) ho (box_open _ _ _ _)
    (fun z hz hn => ?_)
  rcases hz with h|h
  · exact .inl h
  rcases hn.lt_or_gt with h'|h'
  · exact .inl h'
  exact .inr ⟨h.1,h',h.2⟩

theorem frame_split (q : Lower.Source G τ ℱ) (c a s w : ℝ) :
    𝓜 (box c (a+s/3) (-s) w) ≤ join (𝓜 (lower c a s)) (𝓜 (tip c a s w)) := by
  refine q.horizontal.join (t := 0) (box_open _ _ _ _) (box_open _ _ _ _) (box_open _ _ _ _)
    (fun z hz hn => ?_)
  rcases hn.lt_or_gt with h|h
  · exact .inl ⟨by linarith only [hz.1,hz.2.1,h],hz.2.1,h⟩
  exact .inr ⟨hz.1,h,hz.2.2⟩

def mid (p : Pair G X u h) (c a r : ℝ) :=
  join (planeNet G.net (below 0)) (conjugate p.right (planeNet G.net (lower c a (100*r))))

theorem below_open : IsOpen (below 0) := isOpen_lt Complex.continuous_im continuous_const
theorem above_open : IsOpen (above 0) := isOpen_lt continuous_const Complex.continuous_im

theorem mid_le (q : Lower.Source G τ ℱ) (p : Pair G X u h) (d : Scale c a r u h) :
    mid p c a r ≤ join (𝓜 (below 0)) (conjugate p.left (𝓜 (tip c a (10000*r) (16*u*h)))) := by
  have ht : conjugate p.left (𝓜 (below 0)) ≤ 𝓜 (below 0) :=
    p.left_out below_open below_open (fun _ => d.reverse)
  have hb := p.transit (A := lower c a (100*r)) (box_open _ _ _ _)
    (below_open.union (edge_open _ _ _)) (fun _ => d.link)
  rw [conjugate_mul] at hb
  have he : a+3000*r ≤ a+10000*r/3 := by linarith only [d.margin.1]
  have hi := hb.trans (q.planar.isotone (union_subset_union Subset.rfl
    (show edge c (a+3000*r) (16*u*h) ⊆ edge c (a+10000*r/3) (16*u*h) from
      fun _ hz => ⟨hz.1.trans_le he,hz.2⟩)))
  have hh := conjugate_le.mp (hi.trans (edge_split q _ _ _ _))
  rw [inv_inv,conjugate_join] at hh
  exact join_le.mpr ⟨le_join_left _ _,hh.trans (join_mono ht le_rfl)⟩

theorem near_le (q : Lower.Source G τ ℱ) (p : Pair G X u h) (d : Scale c a r u h)
    (ha : IsOpen A) (hs : A ⊆ box c a 0 h) :
    𝓜 A ≤ join (mid p c a r) (conjugate p.right (𝓜 (tip c a (100*r) (16*u*h)))) := by
  have he : a+20*r ≤ a+100*r/3 := by linarith only [d.margin.1]
  have hu := carry_inv p.right_in ha (box_open _ _ _ _) (fun _ hz => d.near (hs hz))
  have hi := hu.trans (conjugate_mono p.right ((q.planar.isotone (show
    box c (a+20*r) (-(100*r)) (16*u*h) ⊆ box c (a+100*r/3) (-(100*r)) (16*u*h)
      from fun _ hz => ⟨hz.1.trans_le he,hz.2⟩)).trans (frame_split q _ _ _ _)))
  rw [conjugate_join] at hi
  exact hi.trans (join_mono (le_join_right _ _) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
