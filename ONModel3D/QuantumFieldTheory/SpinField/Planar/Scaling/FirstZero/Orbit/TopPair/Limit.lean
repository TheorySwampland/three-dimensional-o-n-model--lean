module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Cap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Limit.Identity

/-! At a common cluster table the complete remote column has the unit
reading of the selected sample. The two endpoint caps and the local
covariances then give the marked identity for the moving pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

open Collision Filter QFTInfra.Foundation
open List (replicate)
open Pole (tip)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ : ℝ} {q : Cycle} {d : ℕ}

theorem mark_limit_at (h : SelectedAt ν S z μ Γ q)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d)
    {ι : Type*} {U : Ultrafilter ι} {R : ι → ℝ} {x y : ι → Point 2} {B p : ℝ}
    (hr : Tendsto R (U : Filter ι) q.far) (hx : ∀ᶠ a in (U : Filter ι), ‖x a‖ ≤ 2)
    (hy : ∀ᶠ a in (U : Filter ι), 0 < y a 0 ∧ y a 0 < 1 ∧ x a ≠ y a)
    (hbnd : ∀ᶠ a in (U : Filter ι),
      Γ.kernel 0 (y a) ≤ B ∧ Γ.kernel tip (y a) ≤ B ∧
        1 ≤ unitReading μ d * Γ.kernel tip (y a) - (d : ℝ) * unitReading μ d * Γ.kernel 0 (y a))
    (hp : Tendsto (fun a => Γ.kernel (x a) (y a)) (U : Filter ι) (𝓝 p)) :
    ∃ (A : ℕ → ℝ) (K : ℝ), 1 ≤ K ∧
      (∀ i, Tendsto (fun a => markAt q.main ν z Γ (R a) d (x a) (y a) i) (U : Filter ι) (𝓝 (A i))) ∧
      (∀ i, i ≤ 2 → |A i - unitReading μ d * p| ≤ (d : ℝ) * unitReading μ d * B) ∧
      2*A 1 - A 0 - A 2 = 2/(d : ℝ)*K := by
  let T (a : ι) := tableAt q.main ν z Γ (R a) (x a) (y a)
  have hR := (hr.mono_right q.far_le).eventually (eventually_ge_atTop 10)
  have hs : ∀ᶠ a in (U : Filter ι), Stable.Result (T a) := by
    filter_upwards [hR,hx,hy] with a r u v
    exact table_result_at q.main h.toSeparatedBound Γ r u v.1 v.2.1 v.2.2
  have hpair (i j : Fin 3) : ∃ C : ℝ, ∀ᶠ a in (U : Filter ι), (T a [i] [j]).re ≤ C := by
    refine ⟨16 + B + B + (p+1),?_⟩
    filter_upwards [hR,hx,hy,hbnd,hp.eventually_le_const (lt_add_one p),
      hr.eventually (bounded_remote h)] with a r u v hv he hb
    exact (table_pair_at h.toSampleAt r hb u v.1 v.2.1 v.2.2 i j).trans
      (add_le_add (add_le_add (add_le_add le_rfl hv.1) hv.2.1) he)
  obtain ⟨F,hF,ht⟩ := Stable.cluster U hs hpair
  have hcol (P : List (Fin 3)) (hl : P.length = d) :
      F P (replicate d 0) = (unitReading μ d : ℂ) := by
    rw [← hl]
    exact tendsto_nhds_unique (ht P _) (far_table_at h (y := y) hr hx P)
  have hcap (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      F (replicate (d+1) i) (1 :: replicate d 0) = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (ht _ _) tendsto_const_nhds ?_
    filter_upwards [hR,hy] with a r v
    exact table_cap_at h.toSampleAt hd r v.1 v.2.1 i hi
  have hlocal (i : Fin 3) :
      Tendsto (fun a => Γ.kernel (![0,tip,x a] i) (y a))
        (U : Filter ι) (𝓝 (F [i] [1]).re) := by
    refine ((Complex.continuous_re.tendsto _).comp (ht [i] [1])).congr' ?_
    filter_upwards [hR,hx,hy] with a r u v
    exact table_local_at h.toSampleAt r u v.1 v.2.1 v.2.2 i
  have h₀ : (F [0] [1]).re ≤ B := le_of_tendsto (hlocal 0) (hbnd.mono fun _ h => h.1)
  have h₁ : (F [1] [1]).re ≤ B := le_of_tendsto (hlocal 1) (hbnd.mono fun _ h => h.2.1)
  have h₂ : (F [2] [1]).re = p := tendsto_nhds_unique (hlocal 2) hp
  have hlow := ge_of_tendsto (((hlocal 1).const_mul (unitReading μ d)).sub
    ((hlocal 0).const_mul ((d : ℝ) * unitReading μ d))) (hbnd.mono fun _ h => h.2.2)
  obtain ⟨hl,hA,he⟩ := Peak.mark_identity hF hk (hd.positive d le_rfl) hcol hcap h₀ h₁ hlow h₂
  let N : List (Fin 3) := 1 :: replicate d 0
  refine ⟨Top.marked F N 0 1 2 d,Top.K F N 0 1 d,hl,?_,hA,he⟩
  intro i
  have hm : Tendsto (fun a => Top.marked (T a) N 0 1 2 d i) (U : Filter ι)
      (𝓝 (Top.marked F N 0 1 2 d i)) :=
    (Complex.continuous_re.tendsto _).comp (ht (replicate i 0 ++ replicate (d-i) 1 ++ [2]) N)
  exact hm.congr fun a => table_mark_at q.main ν z Γ (R a) d (x a) (y a) i

theorem mark_limit (h : Selected ν S z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d)
    {ι : Type*} {U : Ultrafilter ι} {R : ι → ℝ} {x y : ι → Point 2} {B p : ℝ}
    (hr : Tendsto R (U : Filter ι) q.far) (hx : ∀ᶠ a in (U : Filter ι), ‖x a‖ ≤ 2)
    (hy : ∀ᶠ a in (U : Filter ι), 0 < y a 0 ∧ y a 0 < 1 ∧ x a ≠ y a)
    (hbnd : ∀ᶠ a in (U : Filter ι),
      powerKernel Δ 0 (y a) ≤ B ∧ powerKernel Δ tip (y a) ≤ B ∧
        1 ≤ unitReading μ d * powerKernel Δ tip (y a) - (d : ℝ) * unitReading μ d * powerKernel Δ 0 (y a))
    (hp : Tendsto (fun a => powerKernel Δ (x a) (y a)) (U : Filter ι) (𝓝 p)) :
    ∃ (A : ℕ → ℝ) (K : ℝ), 1 ≤ K ∧
      (∀ i, Tendsto (fun a => mark q.main ν z Δ (R a) d (x a) (y a) i) (U : Filter ι) (𝓝 (A i))) ∧
      (∀ i, i ≤ 2 → |A i - unitReading μ d * p| ≤ (d : ℝ) * unitReading μ d * B) ∧
      2*A 1 - A 0 - A 2 = 2/(d : ℝ)*K :=
  mark_limit_at h.general hd hk hr hx hy hbnd hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair
