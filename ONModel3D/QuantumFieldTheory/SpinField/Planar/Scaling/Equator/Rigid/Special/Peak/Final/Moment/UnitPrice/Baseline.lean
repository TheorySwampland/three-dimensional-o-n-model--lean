module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Each
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtract the endpoint derivative at the physical scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {Z T P N Y₁ Y₂ Z₁ Z₂ ε η C₀ C₁ K₀ K₁ δ γ : ℝ} {j b₀ : ℕ}

open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)

def Priced (F : Frame) (w : Window) (a m δ C N : ℝ) :=
  ∀ ρ L c x, Range 1 ρ L c x m → ∀ ω g, Shape 1 ρ L c ω → Test 1 x g →
    ∀ J, Suitable F 1 c J → ∀ i,
      Two δ C N ρ L c x (endpoint F w a (profile F w ω) ω g J i)

def Baseline (F : Frame) (w : Window) (a m ε C N : ℝ) :=
  ∀ ρ L c x, Range 1 ρ L c x m → ∀ ω g, Shape 1 ρ L c ω → Test 1 x g →
    ∀ J, Suitable F 1 c J → ∀ i,
      Two ε C (a^2*N) ρ L c x (readWeighted F w ω g J i)

theorem endpoints {Y₀ : Shell ν B G} (h : Marked Y₀) :
    ∃ δ > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀,
      ∀ p ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
        Distance.Each Y₀ e p D
          (fun F _ w M a _ _ m => Drift F M a p D → Priced F w a m δ C K) := by
  obtain ⟨δ,hδ,C,hC,e₀,he₀,h⟩ := h

  refine ⟨δ,hδ,C,hC,e₀,he₀,fun e he p hp D hD => ?_⟩
  obtain ⟨K,hK,N,h⟩ := h e he p hp D hD
  refine ⟨K,hK,N,?_⟩
  intro F hF w M a q l m hn hm hw hs hd ρ L c x u ω g s hg J hj i
  exact h F hF w M a q l m hn hm hw hs hd ρ L c x u ω g s hg J
    (fun z => hj.elim (fun h => h.bound z) (fun h => (h z).trans (min_le_left ..))) i

theorem Ready.baseline (h : Ready F S w M a q p D l m e A E X K C α β n)
    (hv : Bridge S n α (portion C β) Z) (hz : 1 ≤ Z) (hf : Focus P) (hp : 1 ≤ P)
    (hx : Priced F w a m δ C₀ N) (hn : 1 ≤ N)
    (h₁ : ε ≤ β/2) (h₂ : ε ≤ δ) (h₃ : 1000*C ≤ C₁) (h₄ : C₀ ≤ C₁) :
    Baseline F w a m ε C₁ (common P (Chart.tariff A) Z K + N) := by
  intro ρ L c x u ω g s hg J hj i
  have ht := Chart.tariff_pos h.optics.price.1
  have hk := h.one
  have hh : 0 ≤ common P (Chart.tariff A) Z K :=
    le_max_of_le_right (by unfold outward; positivity)
  have hy := (h.double hv hz hf hp u s hg hj i).mono u.unit.1 u.size hh h₁ h₃ le_rfl
  have hb := (hx _ _ _ _ u _ _ s hg J hj i).mono u.unit.1 u.size
    (zero_le_one.trans hn) h₂ h₄ le_rfl

  have ho : Continuous ω := by
    have h₀ : Unit.lengths 1 ω = ω := by ext; simp [Unit.lengths]
    exact h₀ ▸ s.continuous u
  have hg' : Continuous g := by
    have h₀ : Unit.test 1 g = g := by ext; simp [Unit.test]
    exact h₀ ▸ hg.continuous one_pos
  have he : readWeighted F w ω g J i / a^2 = value F w a ω g J i -
      endpoint F w a (profile F w ω) ω g J i :=
    unpack h.free h.cap h.bounded (cut_smooth w.f).continuous
      (cut_compact (zero_lt_one.trans_le h.packet.test)) ho hg' J i a
  have h₀ := h.positive
  have eq := (div_eq_iff (pow_ne_zero 2 h₀.ne')).mp he
  rw [eq,mul_comm _ (a^2)]
  exact (hy.sub hb).inflate a

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
