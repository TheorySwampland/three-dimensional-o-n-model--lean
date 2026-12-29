module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Sampling
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory Stress QFTInfra.Foundation
open Letter.Packet.Field Letter.Packet.Field.Annulus.Symmetry
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Odd (Full)
open Stress.Fusion.Odd.Magnet (state)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ d z : ℝ} {n m L : ℕ} {ψ : RealTest}

def probes (n L : ℕ) (d : ℝ) (ψ : RealTest) (f : Fin 2 → RealTest)
    (i : Fin 2) : ℕ → Site → ℝ :=
  weights (((∫ x, ψ x) / (Model.ball n).val^d) • f i) L

private theorem bounded (n L : ℕ) (d : ℝ) (ψ : RealTest) (f : Fin 2 → RealTest) :
    ∃ B : ℝ, ∀ i N, ∀ j ∈ box N, |probes n L d ψ f i N j| ≤ B := by
  let t (i : Fin 2) := ((∫ x, ψ x) / (Model.ball n).val^d) • f i
  let b (i : Fin 2) := SchwartzMap.seminorm ℝ 0 0 (t i)
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  exact ⟨B,fun i N j _ => (weight_bound (t i) L N j).trans (hB ⟨i,rfl⟩)⟩

def characteristic (μ : FieldLaw 2) (f : Fin 2 → RealTest) (c : ℝ) :=
  ∫ ω, Complex.exp (Complex.I * ((c * ∑ j, ω (componentTest j (f j)) : ℝ) : ℂ))
    ∂μ.toMeasure

/-- Recover the characteristic function at all compact two-component
probes from the same digital law and pair of table readings. -/
theorem Source.recover (v : Source Q Δ m A) (hf : Full (normalizedKernel Q) Δ) (hΔ : Δ < 1)
    (hd : d ≤ Δ) (hd₀ : 0 < d)
    (g : Fin 2 → (↥(box n) → A) → ℝ)
    (ho : ∀ i, action v.system v.orthogonal halfTurn ((v.cylinder (g i)).read v.system) =
      -(v.cylinder (g i)).read v.system)
    (hz : ∀ i j, ⟪(v.cylinder (g i)).read v.system,state (normalizedKernel Q) Δ j⟫ =
      if j = i then z else 0)
    (f : Fin 2 → RealTest) (hL : 2*n < L) (hn : ∀ y, 0 ≤ ψ y)
    (hm : 0 < ∫ x, ψ x) (hψ : HasCompactSupport ⇑ψ)
    (h₀ : 0 ∉ tsupport ⇑ψ) (hu : tsupport ⇑ψ ⊆ {x | Critical.Interaction.radius x < 16*(L:ℝ)})
    (hb : tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)})
    (hp : ∀ y : Point 2, HasSum (fun j : Site => ψ (y-(L:ℝ) • embed j)) 1)
    (hs : ∀ j, tsupport ⇑(f j) ⊆ {x | ‖x‖ ≤ (L:ℝ)/4}) :
    Tendsto (discrete v.q g (probes n L d ψ f) L d) atTop
      (𝓝 (characteristic (normalizedLaw Q) f (if d = Δ then z else 0))) := by
  have hr : (Model.ball n).val ≤ 16*(L:ℝ) := by
    have h : 2*(n:ℝ) + 1 ≤ L := by exact_mod_cast (show 2*n + 1 ≤ L from hL)
    change 2*((n:ℝ)+1) ≤ _
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let a := probes n L d ψ f
  let u (i : Fin 2) := weighed v.system ((v.cylinder (g i)).vector v.system).val L (a i)
  have ht := pass v.system f u (fun N => side N^(d-Δ)) (if d = Δ then z else 0)
    (fun i => projected v.system v.orthogonal hf hΔ hd hd₀
      ((v.cylinder (g i)).vector v.system) i (ho i) (hz i) (by omega : 0 < L) hr
      hn hm hψ h₀ hu hb hp (hs i))
  obtain ⟨B,hB⟩ := bounded n L d ψ f
  have he := (draw_limit v g hL a hB (hd.trans_lt hΔ)).add ht
  rw [zero_add] at he
  refine he.congr fun N => ?_
  exact sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
