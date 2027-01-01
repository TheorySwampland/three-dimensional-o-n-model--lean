module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Short
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same physical family supplies weighted angular moments,
common outer truncations and the small central gate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

open Selection.Speed (spacing)
open Stress.Fixed.Construction.Response (mesh mesh_val)
variable {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp} {O : Set (FieldLaw 2)} {j : Peak.Sample}

variable {Y₀ : Shell ν A G} {N : ℝ}

variable {U V X Z : ℝ}

theorem weighted_at (h : Uniform s) : WeightedAt s := by
  obtain ⟨C₀,h₀,ε,hε,C,hC,h⟩ := h
  refine ⟨C₀,h₀,ε,hε,C,hC,fun n => ?_⟩
  obtain ⟨δ,hδ,O,ho,hF,hs⟩ := h n
  refine ⟨δ,hδ,O,ho,hF,fun κ hk r hr => ?_⟩
  obtain ⟨P,hP,hp,K,hK,ξ,hξ,N,hn⟩ := hs κ hk r hr
  refine ⟨2*K+1,by linarith only [hK],N,ξ,hξ,?_⟩
  intro z hz hv hn' hv' M F w B ρ L c x d ω g hω hg J hJ i
  exact weighted (hn z hz hn' hv' hv) hε hP hp hC hK d hω hg hJ i

theorem trimmed_at (h : Uniform s) : TrimmedAt s := by
  obtain ⟨C₀,h₀,ε,hε,C,hC,h⟩ := h
  refine ⟨C₀,h₀,C,hC,fun n => ?_⟩
  obtain ⟨δ,hδ,O,ho,hF,hs⟩ := h n
  refine ⟨δ,hδ,O,ho,hF,fun r hr => ?_⟩
  obtain ⟨P,hP,hp,K,hK,ξ,hξ,N,hn⟩ := hs 1 one_pos r hr
  refine ⟨trimmedPrice K n,trimmed_price hK _,N,ξ,hξ,?_⟩
  intro z hz hv hn' hv' M F w B hB L c x d ℓ hℓ hu hc hx ω g hω hg i
  exact trimmed (hn z hz hn' hv' hv) hε hP hp hC hK hB d hℓ hu hc hx hω hg i

theorem small_gate (h : Uniform s) : SmallGate s := by
  obtain ⟨C₀,h₀,ε,hε,C,hC,h⟩ := h
  obtain ⟨δ,hδ,O,ho,hF,hs⟩ := h 0
  refine ⟨C₀,h₀,δ,hδ,O,ho,hF,?_⟩
  intro r hr D hd η hη
  obtain ⟨P,hP,hp,K,hK,ξ,hξ,N,hn⟩ := hs 1 one_pos r hr
  have ht := (tendsto_rpow_neg_atTop hε).const_mul (cost D K C)
  rw [mul_zero] at ht
  obtain ⟨R,hR,h₁⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually_le_const (half_pos hη))).exists
  have hm : Tendsto (margin r) atTop atTop :=
    (tendsto_id.const_mul_atTop hr.field.1).atTop_div_const (by norm_num)
  have hs' := tendsto_exp_neg_atTop_nhds_zero.comp
    (hm.const_mul_atTop (zero_lt_one.trans_le (exponent_ge 0 hε)))
  obtain ⟨α,hα,Z,h₂⟩ := deep_event s (hs'.eventually_le_const (half_pos hη))
  refine ⟨D*R,one_le_mul_of_one_le_of_one_le hd hR,max N Z,min ξ α,lt_min hξ hα,?_⟩
  intro z hz hv hn' hv'
  have hs₁ := hn z hz ((le_max_left ..).trans hn') (hv'.trans (min_le_left ..)) hv
  have hs₂ := h₂ z hz ((le_max_right ..).trans hn') (hv'.trans (min_le_right ..))
  intro M F w B ρ L c x d hB hρ hL hc hx ω g hω hg J hJ hj i
  exact short hs₁ hP hp hC hK hd hR h₁ hs₂ d hB hρ hL hc hx hω hg hJ hj i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
