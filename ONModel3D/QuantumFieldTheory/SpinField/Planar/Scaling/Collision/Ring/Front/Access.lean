module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Definition

/-! Uniform transfer of the geometry of the exterior labels to the
layer inequalities. The finite set of possible radii fixes the mesh
threshold independently of the positions and the number of labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian Replica
open Replica.Free (Legs)
open Harmonic.Spatial (point)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn}
    {Γ : Gauge} {Δ C M T η : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {R : Finset ℝ}

private def AcrossAt (ν : State) (z : UnitFn) (Γ : Gauge) (n : ℕ) (u : ℝ) :=
  ∀ i k : Site, u / 4 ≤ dist (point n i) (point n k) →
    Free.edge ν i k ≤ leftUnit z n * rightUnitAt z Γ n u / 4

private theorem PlanAt.links (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, (∀ u ∈ R, AcrossAt ν z Γ n u) ∧
      ∀ (i : Site) (j : K) (u : ℝ), u = r j ∨ u ∈ R →
        (∀ x ∈ (D j).region, u / 4 ≤ dist (point n i) x) →
        |fields D z n t| j i = 0 ∧ ∀ k, |fields D z n t| j k ≠ 0 →
          Free.edge ν i k ≤ leftUnit z n * rightUnitAt z Γ n u / 4 := by
  have h₁ : ∀ᶠ n : ℕ in Γ.net, ∀ u ∈ R, AcrossAt ν z Γ n u :=
    (eventually_all_finset R).mpr fun u hu => h.edge_quarter (hR u hu)
  have h₂ : ∀ᶠ n : ℕ in Γ.net, ∀ j, AcrossAt ν z Γ n (r j) :=
    eventually_all.mpr fun j => h.edge_quarter (hp.profile j).pos
  filter_upwards [h₁,h₂,(hp.active_region z).filter_mono Γ.late] with n hR' hd hm
  refine ⟨hR',fun i j u hu hx => ?_⟩
  have he : 0 < u ∧ AcrossAt ν z Γ n u := by
    rcases hu with rfl | hu
    · exact ⟨(hp.profile j).pos,hd j⟩
    · exact ⟨hR u hu,hR' u hu⟩
  refine ⟨?_,fun k hk => he.2 i k (hx _ (hm j k hk))⟩
  by_contra hi
  have hh := hx _ (hm j i hi)
  rw [dist_self] at hh
  exact (div_pos he.1 (by norm_num : (0:ℝ) < 4)).not_ge hh

theorem PlanAt.access (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs}, Range R b → Front n r D b P N →
      Layer.Access ν |fields D z n t| (leftUnit z n) (fun j => rightUnitAt z Γ n (r j))
        (fun _ => leftUnit z n) (budgetAt z Γ n b) P N := by
  filter_upwards [hp.links h hR] with n hn b P N hb hf
  refine {
    ha := fun _ => leftUnit_pos z n
    hb := fun i => rightUnitAt_pos z Γ n (hR _ (hb i))
    left := fun i hi j => hn.2 i.2 j _ (.inl rfl) (hf.left i hi j)
    right := ?_
    plain := fun i hi l hl he => hn.1 _ (hb l.2) _ _ (hf.plain i hi l hl he) }
  intro i hi j
  rw [budgetAt,mul_comm (rightUnitAt z Γ n (b i.2))]
  exact hn.2 i.2 j _ (.inr (hb i.2)) (hf.right i hi j)

theorem PlanAt.test (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
      Range R b → ScreenAt n r D b P N A L Γ →
      Layer.Test ν |fields D z n t| (leftUnit z n) (fun j => rightUnitAt z Γ n (r j))
        (fun _ => leftUnit z n) (budgetAt z Γ n b) P N A (leftUnit z n * L) := by
  filter_upwards [hp.links h hR,hp.access h hR] with n hn ha b P N A L hb hs
  refine {
    toAccess := ha hb hs.toFront
    hr := mul_pos (leftUnit_pos z n) (zero_lt_one.trans_le hs.one)
    a_le := fun _ _ => le_mul_of_one_le_right (leftUnit_pos z n).le hs.one
    b_le := fun i hi => mul_le_mul_of_nonneg_left (hs.bound i hi) (leftUnit_pos z n).le
    zero := fun i hi j => (hn.2 i j _ (.inl rfl) (hs.out i hi j)).1
    out := fun i hi j => (hn.2 i j _ (.inl rfl) (hs.out i hi j)).2
    back := ?_
    source := fun x hx i hi => hn.1 _ (hb i) _ _ (hs.source x hx i hi)
    target := fun y hy i hi => hn.1 _ (hb y.2) _ _ (hs.target y hy i hi) }
  intro i hi j x hx
  rw [budgetAt,mul_comm]
  exact (hn.2 i j _ (.inr (hb i)) (hs.back i hi j)).2 x hx

theorem Plan.access (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs}, Range R b → Front n r D b P N →
      Layer.Access ν |fields D z n t| (leftUnit z n) (fun j => rightUnit z Δ n (r j))
        (fun _ => leftUnit z n) (budget z Δ n b) P N :=
  hp.general.access (h.control hg) hR

theorem Plan.test (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {A : Set Site} {L : ℝ},
      Range R b → Screen n r D b P N A L Δ →
      Layer.Test ν |fields D z n t| (leftUnit z n) (fun j => rightUnit z Δ n (r j))
        (fun _ => leftUnit z n) (budget z Δ n b) P N A (leftUnit z n * L) := by
  filter_upwards [hp.general.test (h.control hg) hR] with n ha b P N A L hb hs
  exact ha hb hs.general

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
