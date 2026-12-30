module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Turn

/-! A signed reading changes sign under the two half turns moving
its axis. This property passes to its radial representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole shrink
open Stress.Fusion.Odd hiding site shrink
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}

open Stress.Fixed (Observable)
open Horizon (Scale)
open Substitute (pulse atom pegs pitch gain)
open Buffer (shrink shrink_pos)
open Truncate (Strong high)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {m : Scale ν S hS p Q} {r : Bond.Radial Q Δ μ} {W : Ultrafilter ℕ}
    {s : ℝ} {u : ℕ → Site} {w : ℕ → ℕ} {l : ℕ → Observable → ℝ}


open Length.Weak (level level_pos level_sq)
open Truncate.Probe (spin spin_continuous Small Spaced)
variable {v a : ℕ → ℕ} {δ ε N γ : ℝ} {d : ℕ}

open Local (Flip)

def rotation (j : Fin 3) : Flip := fun i => decide (i ≠ j)

theorem lattice_turn (j : Fin 3) (z : Site) (k : Fin 3) :
    (rotation j).act z k = if k = j then z k else -z k := by
  by_cases h : k = j <;> simp [Local.Flip.act,rotation,h]

def Alternating (j : Fin 3) (f : Observable → ℝ) : Prop :=
  ∀ k, j ≠ k → ∀ X : Observable, Continuous X →
    f (fun σ => X (σ ∘ (rotation k).act)) = -f X

def RealPart (f : Observable → ℝ) : Prop :=
  ∀ b : Word, ¬realWord b → ∀ t : ℝ, ∀ z : Fin b.length → Site,
    f (Heat.Component.test t b.label z) = 0

theorem alternating (hW : (W : Filter ℕ) ≤ atTop)
    {x : Magnetic r.K Δ} (hx : m.Represents r l W x)
    (hs : ∀ᶠ n in atTop, Alternating i (l n)) : Signed r.K Δ i x := by
  have h := m.geometry r
  intro j hj
  apply inner_vector_ext
  intro b
  let z := m.round b
  have hz := m.tracks_round b
  let y n := (rotation j).act ∘ z n
  have hg : Good (half j ∘ b.point) := b.good.plane (pair_lt j).ne _
  let A := hg.word b.label
  have ht : m.Tracks A y := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun k => ?_
    have hh := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz a) k
    change Tendsto (fun n => m.atSite n ((rotation j).act (z n a)) k)
      atTop (𝓝 (half j (b.point a) k))
    rw [half_apply]
    split
    · rename_i hk
      refine hh.congr fun n => ?_
      simp only [Horizon.Scale.atSite,position,lattice_turn,hk,ite_true,z]
      rfl
    rename_i hk
    refine hh.neg.congr fun n => ?_
    simp only [Horizon.Scale.atSite,position,lattice_turn,ite_eq_right hk,z,
      Int.cast_neg,mul_neg]
    rfl
  have he : vector (magneticExtension r.K) Δ A =
      flip r.K Δ j (vector (magneticExtension r.K) Δ b) := by
    rw [vector_eq_state,vector_eq_state,Dose.Leg.flip,turn_state h.conformal (pair_lt j).ne _ _ b.good]
    rfl
  have h₁ := hx A y ht
  have h₂ := (hx b z hz).neg
  have hh := tendsto_nhds_unique h₁ (h₂.congr' <| (hs.filter_mono hW).mono fun n hn =>
    (hn _ hj _ (m.continuous_sample r b z n)).symm)
  rw [he] at hh
  rw [inner_neg_left,← hh]
  have hf := h.flip_inner j x (flip r.K Δ j (vector (magneticExtension r.K) Δ b))
  rwa [h.flip_twice] at hf

theorem quiet (h : Cost m l γ) (hg : 0 ≤ γ) (hγ : γ ≤ 95/32)
    (hp : ∀ᶠ n in atTop, RealPart (l n))
    (hb : ∀ W : Ultrafilter ℕ, (W : Filter ℕ) ≤ atTop → ∀ x ∈ Band (magneticExtension r.K) Δ γ,
      m.Represents r l W x → Blank r.K Δ x) : Quiet m r l := by
  intro b z hz
  by_cases hr : realWord b
  · refine (tendsto_iff_ultrafilter _ _ _).mpr fun W hW => ?_
    obtain ⟨x,hx,hr'⟩ := h.power.reading r h.reading hg hγ hW
    have hv := hr' b z hz
    have he : vector (magneticExtension r.K) Δ b ∈ realSpan r.K Δ :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨b,hr⟩,rfl⟩)
    rwa [hb W hW x hx hr' _ he] at hv
  exact tendsto_const_nhds.congr' (hp.mono fun _ hn => (hn b hr _ _).symm)

theorem Data.primary (D : Data r e i) (h : Cost m l Δ)
    (hp : ∀ᶠ n in atTop, RealPart (l n))
    (hu : Tendsto (fun n => m.atSite n (u n)) atTop (𝓝 (site i)))
    (hz : Tendsto (fun n => l n (poleTest m r u n)) atTop (𝓝 0)) : Quiet m r l := by
  refine quiet h D.line.pos.le (by linarith only [r.upper]) hp fun W hW x hx hr => ?_
  exact D.line.blank hx (tendsto_nhds_unique (pole_read hr hu) (hz.mono_left hW))

theorem Data.descendant (D : Data r e i) (he : Dose.Budget.Eliminates ν)
    {f : ℕ → Observable → ℝ} (hl : Cost m l (Δ+1)) (hf : Cost m f Δ)
    (hp : ∀ᶠ n in atTop, RealPart (l n)) (hs : ∀ᶠ n in atTop, Alternating i (l n))
    (hu : Tendsto (fun n => m.atSite n (u n)) atTop (𝓝 (site i)))
    (hz : ∀ᶠ n in atTop, l n (poleTest m r u n) = f n (poleTest m r u n))
    (hm : Tendsto (marked m r u (l-f)) atTop (𝓝 0)) : Quiet m r l := by
  refine quiet hl (by linarith only [r.lower]) (by linarith only [r.upper]) hp
    fun W hW x hx hr => ?_
  exact D.fit he (by linarith only [r.upper]) hW hr hx (alternating hW hr hs)
    hl hf hu hz (hm.mono_left hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
