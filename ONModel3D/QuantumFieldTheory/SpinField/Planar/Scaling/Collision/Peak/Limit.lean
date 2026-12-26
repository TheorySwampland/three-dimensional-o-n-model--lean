module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Limit.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Cap

/-! Use one limiting table for all the marked words. The separate
bounds on local entries pass to that table together with the lower
bound on their difference. No separate limits of the sites are needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open Filter QFTInfra.Foundation
open List (replicate)
open Pole (tip)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {b : ℕ → ℝ} {d : ℕ}

theorem mark_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b)
    (hd : Terminal.Degree b d) (hk : 2 ≤ d)
    {ι : Type*} {U : Ultrafilter ι} {R : ι → ℝ} {x y : ι → Point 2} {B p : ℝ}
    (hr : Tendsto R (U : Filter ι) atTop) (hx : ∀ᶠ a in (U : Filter ι), ‖x a‖ ≤ 2)
    (hy : ∀ᶠ a in (U : Filter ι), 0 < y a 0 ∧ y a 0 < 1 ∧ x a ≠ y a)
    (hbnd : ∀ᶠ a in (U : Filter ι),
      powerKernel Δ 0 (y a) ≤ B ∧ powerKernel Δ tip (y a) ≤ B ∧
        1 ≤ b d * powerKernel Δ tip (y a) - (d : ℝ) * b d * powerKernel Δ 0 (y a))
    (hp : Tendsto (fun a => powerKernel Δ (x a) (y a)) (U : Filter ι) (𝓝 p)) :
    ∃ (A : ℕ → ℝ) (K : ℝ), 1 ≤ K ∧
      (∀ i, Tendsto (fun a => mark ν z Δ (R a) d (x a) (y a) i) (U : Filter ι) (𝓝 (A i))) ∧
      (∀ i, i ≤ 2 → |A i - b d * p| ≤ (d : ℝ) * b d * B) ∧
      2*A 1 - A 0 - A 2 = 2/(d : ℝ)*K := by
  let T (a : ι) := table ν z Δ (R a) (x a) (y a)
  have hR := hr.eventually (eventually_ge_atTop 10)
  have hs : ∀ᶠ a in (U : Filter ι), Stable.Result (T a) := by
    filter_upwards [hR,hx,hy] with a r u v
    exact table_result h.toRegular hg r u v.1 v.2.1 v.2.2
  have hpair (i j : Fin 3) : ∃ C : ℝ, ∀ᶠ a in (U : Filter ι), (T a [i] [j]).re ≤ C := by
    refine ⟨16 + B + B + (p+1),?_⟩
    filter_upwards [hR,hx,hy,hbnd,hp.eventually_le_const (lt_add_one p)] with a r u v hv he
    exact (table_pair h hg hu r u v.1 v.2.1 v.2.2 i j).trans
      (add_le_add (add_le_add (add_le_add le_rfl hv.1) hv.2.1) he)
  obtain ⟨F,hF,ht⟩ := Stable.cluster U hs hpair
  have hcol (P : List (Fin 3)) (hl : P.length = d) :
      F P (replicate d 0) = (b d : ℂ) := by
    rw [← hl]
    exact tendsto_nhds_unique (ht P _) (far_table h hg hb (y := y) hr hx P)
  have hcap (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      F (replicate (d+1) i) (1 :: replicate d 0) = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (ht _ _) tendsto_const_nhds ?_
    filter_upwards [hR,hy] with a r v
    exact table_cap h hg hb hd r v.1 v.2.1 i hi
  have hlocal (i : Fin 3) :
      Tendsto (fun a => powerKernel Δ (![0,tip,x a] i) (y a))
        (U : Filter ι) (𝓝 (F [i] [1]).re) := by
    refine ((Complex.continuous_re.tendsto _).comp (ht [i] [1])).congr' ?_
    filter_upwards [hR,hx,hy] with a r u v
    exact table_local h hg hu r u v.1 v.2.1 v.2.2 i
  have h₀ : (F [0] [1]).re ≤ B := le_of_tendsto (hlocal 0) (hbnd.mono fun _ h => h.1)
  have h₁ : (F [1] [1]).re ≤ B := le_of_tendsto (hlocal 1) (hbnd.mono fun _ h => h.2.1)
  have h₂ : (F [2] [1]).re = p := tendsto_nhds_unique (hlocal 2) hp
  have hlow := ge_of_tendsto (((hlocal 1).const_mul (b d)).sub
    ((hlocal 0).const_mul ((d : ℝ) * b d))) (hbnd.mono fun _ h => h.2.2)
  obtain ⟨hl,hA,he⟩ := mark_identity hF hk (hd.positive d le_rfl) hcol hcap h₀ h₁ hlow h₂
  let N : List (Fin 3) := 1 :: replicate d 0
  refine ⟨Top.marked F N 0 1 2 d,Top.K F N 0 1 d,hl,?_,hA,he⟩
  intro i
  have hm : Tendsto (fun a => Top.marked (T a) N 0 1 2 d i) (U : Filter ι)
      (𝓝 (Top.marked F N 0 1 2 d i)) :=
    (Complex.continuous_re.tendsto _).comp (ht (replicate i 0 ++ replicate (d-i) 1 ++ [2]) N)
  exact hm.congr fun a => table_mark ν z Δ (R a) d (x a) (y a) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
