module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Form
import Mathlib.Tactic.Linarith

/-! The ordinary cap endpoints, the starting disk, and all shifted
polar disks require the same local form identity. Its normalization
is fixed by the actual modular difference. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

open Set Metric Real Filter
open Loop (patch)
open Loop.Ratio (radius)
open Refined.Dyadic (step region)
open Refined.Surface (State)
open Refined.Reading (Ordinary)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {z : ℝ × ℝ}
    {c : ℂ} {ρ t b T Δ : ℝ} {F : ℝ → ℝ}

def Placed (z : ℝ × ℝ) (c : ℂ) (b ρ : ℝ) : Prop :=
  (c = 0 ∧ b = size z ρ) ∨
    (c = 1 ∧ b = Physical.thickness (radius z) ∧ ρ = z.2)

def Charge (G : Ground H) (x : H) (z : ℝ × ℝ) (t : ℝ) : Prop :=
  ∀ (c : ℂ) (b ρ : ℝ), ρ ∈ Icc (2/5:ℝ) (11/5) → cos ρ ≠ 0 → Placed z c b ρ →
    Target (Table.net G z) (radius z) c b → Select.Aligned (radius z) t (ball c b) →
    ∃ δ i o d, Pair (Table.net G z) (radius z) c b δ i o ∧
      Window.innerForm (Table.net G z) G.vacuum (radius z) (step t) c b i o x = flux ρ (fun _ => d) ∧
      Window.outerForm (Table.net G z) G.vacuum (radius z) (step t) c b i o x = flux (π-ρ) (fun _ => d)

def Charges (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∀ᶠ T in atTop, ∀ z ∈ patch, ∀ t ∈ Ioo (1:ℝ) 2, Charge G (ξ T) z t

theorem positions (hz : z ∈ patch) (j : Location) :
    Placed z j.center (j.size (radius z)) (j.angle z) := by
  cases j
  · exact .inl ⟨rfl,(eq_div_iff (orbit_pos hz).ne').mpr ((mul_comm ..).trans (Table.scales hz).1)⟩
  · exact .inl ⟨rfl,(eq_div_iff (orbit_pos hz).ne').mpr ((mul_comm ..).trans (Table.scales hz).2)⟩
  exact .inr ⟨rfl,rfl,rfl⟩

theorem Charge.value [TopologicalSpace.SeparableSpace H]
    (h : Charge G (ξ T) z t) (ht : 0 < t)
    (hs : State G (ξ T) (Level.orbit z)) (hΩ : ‖G.vacuum‖ = 1) (hx : ‖ξ T‖ = 1)
    (ho : Ordinary (Table.net G z) (ξ T) G.vacuum (radius z))
    (hd : Dyadic.Decay (Table.net G z) (ξ T) G.vacuum)
    (hp : MirrorCap.Paired G ξ)
    (hy : ∀ r ∈ Icc (2/5:ℝ) (11/5), excess G ξ F Δ T r = excess G ξ F Δ T (π-r))
    (hr : ρ ∈ Icc (2/5:ℝ) (11/5)) (hr' : ρ ∈ Ioo 0 π) (hc : cos ρ ≠ 0)
    (he : Placed z c b ρ) (g : Target (Table.net G z) (radius z) c b)
    (ha : Select.Aligned (radius z) t (ball c b))
    (U : Motion H) (hU : U G.vacuum = G.vacuum) (hξ : U (ξ T) = ξ T)
    (hm : conjugate U (planeNet G.net (ball 0 (Corner.Shape.radius ρ))) = Table.net G z (ball c b)) :
    Surface.one (Table.net G z) (ξ T) G.vacuum (radius z) (step t) (ball c b) =
      capEnergy F Δ T ρ := by
  obtain ⟨δ,i,o,d,hg,h₁,h₂⟩ := h c b ρ hr hc he g ha
  obtain ⟨K,hK,hk⟩ := ha
  have hb := Dyadic.budget hd ht g.ratio hK hk
  obtain ⟨hi,ho'⟩ := Window.readings hs hΩ hx ho hg (Dyadic.tends ht) hb
  simp only [Window.innerForm,Window.outerForm,Window.form,Window.mass_unit hx] at h₁ h₂
  have hf : balance ρ (Surface.one (Table.net G z) (ξ T) G.vacuum (radius z) (step t) (ball c b))
      (other (Table.net G z (ball c b)) (ξ T) G.vacuum
        (Surface.one (Table.net G z) (ξ T) G.vacuum (radius z) (step t) (ball c b))) = 0 := by
    rw [Table.net,ho'.trans h₂,hi.trans h₁,cancel]
  exact identify_rotated hp hx hr' hc U hU hξ hm (hy ρ hr)
    (v := fun _ => Surface.one (Table.net G z) (ξ T) G.vacuum (radius z) (step t) (ball c b))
    tendsto_const_nhds (hf ▸ tendsto_const_nhds)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar
