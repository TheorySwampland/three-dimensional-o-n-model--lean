module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cluster
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rapid conditional information decay in bounded physical windows
along an arbitrary realization of a conformal cluster. The source may
be changed freely outside the two windows as long as it stays nonnegative. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Reheat (distance distance_limit distance_top)
open Equator.Prior.Sheet (Thin)
open Turn (ensemble tilted)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ τ κ α A B : ℝ} {a : ℕ → Spacing}

theorem bounded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ) (c : Spacing)
    (hτ : τ < 1) (hκ : 0 < κ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) (k : ℕ) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, M^(-τ) ≤ b → ∀ᶠ j in atTop, ∀ᶠ Λ : Finset Site in atTop,
      ∀ {f : ↥Λ → ℝ} {X J Y : Finset Site}, 0 ≤ f → J ∪ X ∪ Y ⊆ Λ →
      (∀ E ⊆ J ∪ X ∪ Y, Thin E B) → (∀ x ∈ X ∪ Y, (a j).val * ‖x‖ ≤ κ) →
      (∀ x ∈ X ∪ Y, ∀ i : ↥Λ, (a j).val * dist i.val x ≤ b → f i ≤ A*M^(3-Δ)*dose z (a j)) →
      (∀ x ∈ X, ∀ i : ↥Λ, (a j).val * dist i.val x ≤ b → α*M^(3-Δ)*dose z (a j) ≤ f i) →
      (∀ x ∈ X, ∀ y ∈ Y, b ≤ (a j).val * dist x y) →
      Equator.Prior.cmi (ensemble (tilted f)) J X Y ≤ 1/(M*b)^k := by
  intro z
  have hΔ := (Sphere.calibrate hν hS hp ⟨a,ha,hl⟩ hs).1.1
  obtain ⟨_,U,_,_,hu⟩ := units hν hS hp ha hl hs c
  obtain ⟨l,hg⟩ := threshold hτ (8 * (A*(U*κ^(3-Δ)))^2) κ k
  obtain ⟨d,hd⟩ := Turn.decay hν hB l (k+1)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hd.and (shells hν hS hp ha hl hs hc c hα d))
  have hn := distance_top ha hκ
  have hscale := hu hn hκ (distance_limit ha hκ)
  filter_upwards [hg Y] with M hM b hb
  let L := M*b/32
  obtain ⟨hM₁,hL,hL',he,hi,hk⟩ := hM b hb
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hM₀ : 0 < M := zero_lt_one.trans_le hM₁
  obtain ⟨hdec,hsh⟩ := hY L hL'
  obtain ⟨q,n,K,t,hq,ht,hq',ht',h⟩ := hsh M hM₀
  have hr := radii (u := L^(l+(k+1)+2)) ha hM₀ hL₀ hκ (by positivity)
    (show 32 * L = M*b by unfold L; ring) hi hq hq' hdec
  filter_upwards [h,hr,hscale,hn.eventually_ge_atTop 1] with j hj hr' hs' hn'
  obtain ⟨R,hR,hg'⟩ := hr'
  have hz := dose_pos z (a j)
  have hx := (budget hν hΔ.le hM₁ hA hn' hs'.2).trans he
  have hδ : 0 ≤ α*M^(3-Δ)*dose z (a j) := by positivity
  have hprice : 0 ≤ 1/L^d := by positivity
  filter_upwards [window hg' ht hδ hprice ht' hj] with Λ hw
  intro f X J D hf hΛ hJ hX hbound hlow hdist
  have hsub : X ∪ D ⊆ move 0 (box (distance (a j) κ)) :=
    fun x h => (mem_distance hκ.le).mpr (hX x h)
  obtain ⟨h₁,h₂,h₃⟩ := hw hf hsub hbound hlow hdist
  exact (hR hg'.first hg'.second hf (by positivity : 0 ≤ A*M^(3-Δ)*dose z (a j)) hx
    (Finset.subset_union_left.trans hsub) (Finset.subset_union_right.trans hsub) hΛ hJ h₁ h₂ h₃).trans hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
end
