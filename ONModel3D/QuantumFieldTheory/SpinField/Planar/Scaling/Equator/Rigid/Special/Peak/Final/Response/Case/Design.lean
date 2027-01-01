module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Choice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the primitive shell and the geometric losses once, before
fixing an approximation order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

def radiusCost (R P ρ L : ℝ) (c x : Point 2) := R*(ρ⁻¹*depth x*L*depth c)^P

structure Design (ν : Construction.Mesh.Grid.Law) (G : Primitive.Control) where
  K : ℝ
  B : ℝ
  Y : Shell ν B G
  large : 13568 ≤ B
  bound : basePrice K + 1 ≤ B
  optic : Optics.Constants ν K
  n : ℕ
  order : 80 ≤ (n:ℝ)*(Y.σ/2)
  σ : Y.σ ≤ 1/8
  α : ℝ
  pos : 0 < α
  e : ℝ
  small : e ∈ Ioc (0:ℝ) (1/100)
  P : ℝ
  cost : 1 ≤ P
  distant : ∀ p ∈ Ioc (0:ℝ) e, ∀ C ≥ (1:ℝ), ∃ D ≥ (1:ℝ), ∃ N : ℝ,
    ∀ (F : Frame) (he : ν = F.ν) (w : Window) (M a q₀ l d : ℝ), N ≤ M →
      Packet F (he ▸ Y) w M a q₀ p C l → Widths w G Y.μ e d M →
      ∀ ρ L c x, Range 1 ρ L c x d → ∀ Ω, Shape 1 ρ L c Ω →
      Ends F w a Ω L c x (radiusCost D P ρ L c x) D α

theorem design (hν : IsFreeBoundaryState betaChi ν) (G : Primitive.Control) :
    Nonempty (Design ν G) := by
  obtain ⟨K,hK⟩ := Optics.constants hν
  obtain ⟨T,hT,ht⟩ := charged_tail hν
  let B := max T (max 13568 (basePrice K+1))
  have hb : 13568 ≤ B := (le_max_left ..).trans (le_max_right ..)
  obtain ⟨Y,hY,_⟩ := Frame.shell hν (show 0 ≤ B by linarith) G
    (by norm_num : (0:ℝ) < 1/8) one_pos
  obtain ⟨α,hα,P,hP,e₀,he₀,he⟩ := ht (show T ≤ B from le_max_left ..) Y hY
  let e := min e₀ (1/100)
  have he' : e ∈ Ioc (0:ℝ) e₀ := ⟨lt_min he₀ (by norm_num),min_le_left ..⟩
  obtain ⟨n,hn⟩ := exists_nat_ge (80/(Y.σ/2))
  refine ⟨⟨K,B,Y,hb,(le_max_right ..).trans (le_max_right ..),hK,n,
    (div_le_iff₀ (half_pos Y.holder.1)).mp hn,hY,α,hα,e,⟨he'.1,min_le_right ..⟩,
    P,hP,?_⟩⟩
  intro p hp C hC
  obtain ⟨D,hD,N,h⟩ := he e he' p ⟨hp.1,hp.2.trans he'.2⟩ C hC
  refine ⟨D,hD,N,?_⟩
  intro F hν' w M a q₀ l d hm hk hw ρ L c x hd Ω hΩ u hu R hR t ht m J hj hr i
  exact h F hν' w M a q₀ l d hm hk hw.domain hw.field hw.outer hw.tiny hw.extra
    ρ L c x hd Ω _ hΩ hu.wide hu.positive t ht Ω (fun _ => by simp)
    R hR m J hj hr i

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
