module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Exchange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pay for one marked step of the paired trial. Both contact
rounds use the same registration as in the uncut partition, with
the exterior argument retained throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical
open Real (exp)
open Shield.Frontier.Letter (Anchored)
open Spherical.Pressure.Fusion (Budget degree)
variable {I J X Y A : Type} {G : Gas I} {S : Finset I} {H : Gas X}
    {T : Finset (Finset X)} {a : I → ℂ} {u : ℝ} {K j : ℕ}

namespace Level

variable (s : Level G S a H T Y J K j u) {P : Finset Y} {D : Finset I}

structure Choice (P : Finset Y) where
  first : Finset (Atom I)
  inside : first ⊆ atoms G S
  starting : Attached s.link (s.near P) first
  second : Finset J
  selected : second ⊆ s.domain P first
  linked : Attached (adjacent H (s.domain P first) s.r.site)
    (close H (s.domain P first) s.r.site (s.advance P first)) second

namespace Choice

variable {s} (c : s.Choice P)

def cost := (∑ i ∈ c.first, degree s.d i) + ∑ i ∈ c.second, s.l i

def factor := (∏ i ∈ c.first, extra j s.w i) * ∏ i ∈ c.second, extra j s.v i

def occupied := s.advance P c.first ∪ c.second.biUnion s.r.site

theorem size {n : ℕ} (hp : P.card ≤ n) : c.occupied.card ≤ n + c.cost := by
  rw [cost,← add_assoc]
  exact Parents.count hp c.inside s.sizes s.size c.selected

theorem positive : 0 ≤ c.factor := mul_nonneg
  (prod_nonneg fun i _ => mul_nonneg (by positivity) (s.bound.nonneg i))
  (prod_nonneg fun i _ => mul_nonneg (by positivity) (s.nonneg i))

end Choice

variable [CommRing A] [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ}

def retain (D : Finset I) (V : I → A) (Z : Finset (Atom I)) :=
  part G S (entry G s.rank a (suppress D V)) Z

def fixed (D : Finset I) (V : I → A) (W : J → A) (c : s.Choice P) :=
  s.retain D V c.first * compatibleProduct (lift (blocks s.F) s.r.label) W c.second

def Ready (P : Finset Y) (D : Finset I) (V : I → A) (W : J → A) (φ : A →ₗ[ℂ] ℂ) :=
  ∀ Z ⊆ atoms G S, Attached s.link (s.near P) Z →
    Exchange (blocks s.F) (s.live P Z) (activity G s.rank S a V) (s.r.original W)
      (Debit.left φ (s.retain D V Z))

variable {s} {W : J → A} {V : I → A} {B t p z c : ℝ} {n : ℕ}

def rate (K : ℕ) (u : ℝ) (j : ℕ) := (K:ℝ)*(u*(1/2)^j)

theorem visit (hx : s.Ready P D V W φ) (hp : P.card ≤ n) (hu : 0 ≤ u)
    (hK : K*u ≤ 1) (ht : rate K u j + t ≤ 1) (hz : 0 ≤ z) (hp' : 0 ≤ p)
    (hc : G.partition a S = (c:ℂ)) (hc' : 0 ≤ c)
    (hd : D ⊆ S) (hl : ∀ i ∈ S, i ∉ D → ¬ s.Q.Apart P (s.U i))
    (more : ∀ e : s.Choice P,
      Debit B (n+e.cost) t (p*e.factor) z
        (φ (s.fixed D V W e * (blocks H).partition (s.r.result W) (away H T e.occupied)))) :
    Debit B n (rate K u j + (rate K u j + t)) p (c*z) (φ (G.partition V D)) := by
  have hn : ∀ i, 0 ≤ extra j s.w i :=
    fun i => mul_nonneg (by positivity) (s.bound.nonneg _)
  have hn' : ∀ i, 0 ≤ extra j s.v i :=
    fun i => mul_nonneg (by positivity) (s.nonneg _)
  refine Debit.marked V s.localGas s.order hd s.tracks ?_ ?_ hc hc' hn hz hp' ht
    (s.lower.ticket hu hK hp s.sizes s.sites) ?_
  · exact fun i hi k hk he => mem_filter.mpr ⟨hk,s.overlap i hi k hk he⟩
  · exact fun i hi he => mem_filter.mpr ⟨inl_mem_disjSum.mpr hi,hl i hi he⟩
  intro Z hZ hA
  have hD : s.domain P Z ⊆ s.r.domain := fun i hi => (mem_over.mp hi).1
  let upper : Reach H (s.domain P Z) s.r.site K :=
    ⟨s.upper.neighbors,fun x y h i hi => s.upper.hit x y h i (hD hi),s.upper.size⟩
  have he : t ≤ 1 := by
    have : 0 ≤ rate K u j := by unfold rate; positivity
    linarith
  refine Debit.registered s.r (hx Z hZ hA) (s.parents.live (P := P) (V := Z)) hn' hz
    (mul_nonneg hp' (prod_nonneg fun i _ => hn i)) he
    (upper.ticket hu hK (Cap.count hp hZ s.sizes) (fun i hi => s.size i (hD hi))
      (s.second _ hD)) ?_
  dsimp only
  intro R hR hl'
  let e : s.Choice P := ⟨Z,hZ,hA,R,hR,hl'⟩
  have hm := more e
  unfold fixed Choice.cost Choice.factor at hm
  rw [← add_assoc,← mul_assoc p,mul_assoc (s.retain _ _ _)] at hm
  exact hm

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
