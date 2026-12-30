module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Label
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! Joint analytic readings of any number of copies of the
normalized cubic observable and any number of magnetic legs. The
per-leg constants are independent of the length of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Peak.Wall (terminal tendsto_terminal)

abbrev Symbol := Option (Fin 2)
abbrev Collection := ∀ m : ℕ, (Fin m → Symbol) → Config 2 m → ℝ

def slot (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (A : Observable) :
    Symbol → Observable
  | none => A
  | some k => magnetic ν t k

def cost (B D β r : ℝ) : Symbol → ℝ
  | none => B / r ^ 3
  | some _ => D * r ^ (-β)

def slots {m : ℕ} (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℕ → ℝ) (X : ℕ → Observable)
    (v : Fin m → Symbol) (j : ℕ) (i : Fin m) := slot ν (t j) (X j) (v i)

structure Table (u : Ultrafilter ℕ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (t : ℕ → ℝ) (X : ℕ → Observable) where
  B : ℝ
  D : ℝ
  β : ℝ
  C : ℝ
  scalar : 0 < B
  spin : 0 < D
  exponent : β ∈ Ioo (1/2 : ℝ) (3/4)
  positive : 0 < C
  H : Collection
  read : ∀ {m : ℕ} (v : Fin m → Symbol),
    Reads u (mesh ∘ terminal ∘ t) (product ν (slots ν t X v)) (H m v)
  bound : ∀ {m : ℕ} (v : Fin m → Symbol) {r : Fin m → ℝ} {y : Config 2 m},
    (∀ i, r i ∈ Ioc (0 : ℝ) 1) →
    (Pairwise fun i j => 10 * (r i + r j) < dist (y i) (y j)) →
    |H m v y| ≤ C ^ m * ∏ i, cost B D β (r i) (v i)

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {X : ℕ → Observable}

theorem table (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto t u atTop) (hx : PowerPrice u (terminal ∘ t) X 3) :
    Nonempty (Table u ν t X) := by
  obtain ⟨B, hB, hb⟩ := hx
  obtain ⟨β, hβ, D, hD, hd⟩ := magnetic_price (u := u) hν
  obtain ⟨C, hC, hc⟩ := Gap.Compact.productControl hν ht
  have hN := tendsto_terminal.comp hn
  have hp (s : Symbol) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      0 < cost B D β r s ∧ Priced ↑u (fun j => ⌊r * terminal (t j)⌋₊)
        (fun j => slot ν (t j) (X j) s) (cost B D β r s) := by
    cases s with
    | none => exact ⟨div_pos hB (pow_pos hr.1 _), hb r hr.1⟩
    | some k => exact ⟨mul_pos hD (Real.rpow_pos_of_pos hr.1 _), hd hn k r hr⟩
  have hw (m : ℕ) (v : Fin m → Symbol) : Walls u (terminal ∘ t) (slots ν t X v) :=
    fun i r hr => ⟨_, hp (v i) r hr⟩
  choose H hH using fun m v => (hw m v).reads hν ht hN
  refine ⟨B, D, β, C, hB, hD, hβ, hC, H, fun {_} v => hH _ v, ?_⟩
  intro m v r y hr hs
  exact (hH m v).price hN hc hC (fun i => (hr i).1) hs
    (fun i => (hp _ _ (hr i)).2)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
