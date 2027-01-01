module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Read.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Late
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the common grid and aperture thresholds before all
physical parameters. The same constants work for the remote
unit test and for the endpoint estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

variable {R T N n P Z J E V : ℝ}

variable {C φ η : ℝ} {mode : Endpoint.Mode}
open Source.Distant (proximity)
open Scale (thin)

open Source.Insertion (coefficient)
open Source.Distant (bulk bulk_pos)
open Equator.Quiet.Profile.Insertion (cut_mem cut_zero)
variable {j : Site → ℝ} {i : Fin 3}

open Source.Distant (capacity capacity_pos center_price proximity_price exterior_sum)
open Equator.Quiet.Profile.Insertion (dyadicCost dyadicCost_ge)
open scoped Classical

structure Factory (ν : Construction.Mesh.Grid.Law) {A : ℝ} {G : Primitive.Control}
    (S : Shell ν A G) (D δ e₀ E n : ℝ) : Prop where
  positive : 1 ≤ E
  make : ∀ (F : Frame) (h : ν = F.ν) {w M a q l m e p}, e ∈ Ioc 0 e₀ →
    p ∈ Ioc 0 e₀ → n ≤ M → Packet F (h ▸ S) w M a q p D l → m ≤ e*M →
    w.L ≤ exp (e*M) → w.u ≤ e →
    ∀ {ρ L c x}, Range 1 ρ L c x m → ∀ {ω g}, Shape 1 ρ L c ω → Wide L c x g →
      0 ≤ g → ∀ {t}, t ∈ Icc (0:ℝ) 1 → ∀ {ω' : Point 2 → ℝ}, (∀ y, |ω' y - ω y| ≤ 1) →
        ∃ b U K φ N V T Z C : ℝ,
          Physical F (h ▸ S) w M a q p D l b U δ K ρ L m c x ω g ω' t ∧
          Setup F.ν (h ▸ S) b U K D δ φ N V T Z C ∧ N ≤ exp F.t ∧
          Z^(δ⁻¹) ≤ E ∧ longCost C δ ≤ E ∧ testCost C N δ ≤ E

theorem factory (hν : IsFreeBoundaryState betaChi ν) (hk : Optics.Constants ν K)
    (hA : Chart.plain K + 1 ≤ A) (S : Shell ν A G) :
    ∃ δ ∈ Ioc (0:ℝ) (1/1000), ∃ e₀ > (0:ℝ),
      ∀ D : ℝ, ∃ E n : ℝ, Factory ν S D δ e₀ E n := by
  have hB : 1 ≤ A := by linarith only [Chart.plain_pos hk.price.1,hA]
  obtain ⟨δ,hδ,φ,N,V,T,h⟩ := Setup.kernels S hν
  obtain ⟨U,hu,hU⟩ := Source.Tail.Band.allow hν hB
  obtain ⟨b,hb⟩ := opening S
  obtain ⟨n,hn⟩ := Fee.late S hb.unit.1 hU hB hb hu
    (show δ ∈ Ioc (0:ℝ) 1 from ⟨hδ.1,by linarith only [hδ.2]⟩) N
  let e₀ := min b (min (1/100:ℝ) (δ/16))
  have he₀ : 0 < e₀ := lt_min hb.unit.1 (lt_min (by norm_num) (div_pos hδ.1 (by norm_num)))
  refine ⟨δ,hδ,e₀,he₀,?_⟩
  intro D
  obtain ⟨Z,C,hs⟩ := h b U K D
  let E := max 1 (max (Z^(δ⁻¹)) (max (longCost C δ) (testCost C N δ)))
  refine ⟨E,max 100 n,le_max_left ..,?_⟩
  intro F hF w M a q l m e p he hp hm hW hm' hw hw' ρ L c x hr ω g hω hg hg' t ht ω' he'
  subst ν
  have h₁ : p ≤ δ/16 := hp.2.trans (min_le_of_right_le (min_le_right ..))
  have h₂ : e ≤ 1/100 := he.2.trans (min_le_of_right_le (min_le_left ..))
  have h₃ : e*M ≤ M/100 := by linarith only [mul_le_mul_of_nonneg_right h₂ hW.depth]
  obtain ⟨s,hN⟩ := hn F rfl ((le_max_right ..).trans hm) hW
    (hw'.trans (he.2.trans (min_le_left ..))) (by linarith only [h₁,hδ.1])
  refine ⟨b,U,K,φ,N,V,T,Z,C,⟨s,hk,hA,h₁,(le_max_left ..).trans hm,
    hm'.trans h₃,hw.trans (exp_le_exp.mpr h₃),hω,hr,hg,hg',ht,he'⟩,hs,hN,?_,?_,?_⟩
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  exact ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
