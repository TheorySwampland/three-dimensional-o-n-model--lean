module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label

/-! The same two endpoint costs work for both parities. Odd numbers
of double marks put both ordinary labels on one side. Even numbers
put them on opposite sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window

open MeasureTheory NonGaussian NonGaussian.NearLeg
open Bridge Bridge.Arm Dipole
open Dipole.Label (Far)
open NearLeg.Label (Location Layout fee rate localSites zone far_ne)
open NearLeg.Mirror (tip)
open Bridge.Occupation (SeparatedCharge)
open Qualification (amplitude)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Return (Active)

def Balanced (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : Site)
    (S : Finset Site) (m l : ℕ) (B : ℝ) : Prop :=
  ∀ X Y : List Site, X.length + Y.length = m → X.length = Y.length →
    (∀ z ∈ X++Y, z ∈ S) → (X++Y).Pairwise (Far l) →
      corr ν ((labels X / labels Y)^2 * (evaluation a / evaluation b)) ≤ B

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a b : Site} {r d : ℕ}

private theorem split_layout {X Y : List Site} {T : Set Site} (h : Location T a b d r)
    (ha : ∀ x ∈ T, Far (2*r) a x) (hs : ∀ z ∈ X++Y, z ∈ T) (hn : (X++Y).Nodup) :
    Layout h.domain X Y [a] [b] := by
  have l := NearLeg.Label.initial h ha hs hn
  have hw (x) (hx : x ∈ T) : ¬ zone r x b :=
    fun hz => far_ne h.pos (hz.boundary (h.right x hx)) rfl
  refine ⟨hn,⟨l.pos.center,?_,?_⟩,⟨l.neg.center,?_,?_⟩,?_,?_,?_⟩
  · exact fun x hx y hy => l.pos.away x hx y (by simp [List.mem_singleton.mp hy])
  · intro x hx he
    obtain rfl := List.mem_singleton.mp he
    exact hw x (hs x (List.mem_append_left Y hx)) (.inl rfl)
  · intro x hx z hz
    rw [List.mem_singleton.mp hz]
    exact hw x (hs x (List.mem_append_right X hx))
  · exact fun x hx he => l.neg.distinct x hx (by simp [List.mem_singleton.mp he])
  · exact fun z hz => l.left _ (by simp [List.mem_singleton.mp hz])
  · exact fun z hz => l.left _ (by simp [List.mem_singleton.mp hz])
  · intro z hz he
    exact h.distinct ((List.mem_singleton.mp hz).symm.trans (List.mem_singleton.mp he))

theorem separated (m : ℕ) :
    ∃ (L : ℕ) (K : ℝ), 3 ≤ L ∧ 0 < K ∧
      ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)}, Active ν → ∀ {r l : ℕ} {a b : Site} {S : Finset Site}
      {W B : ℝ}, 0 < r → L*r ≤ l → a ≠ b → (∀ x ∈ S, Far (2*r) a x) →
      (∀ x ∈ S, Far (2*r) b x) → 0 ≤ W → amplitude ν (r/4) ≤ B →
      (∀ z ∈ localSites (↑S) a r, twoPoint ν (b-z) ≤ W) →
      (∀ x ∈ S, ∀ t, fourPoint ν x x b (tip r t x) ≤ B * W) →
      SeparatedCharge ν a b S m l (K * B^m * W) ∧ Balanced ν a b S m l (K * B^m * W) := by
  obtain ⟨C,hC,hc⟩ := Return.Label.uniform m 2
  obtain ⟨δ,hδ,h₁,hl⟩ := Return.Label.pad_lower m
  obtain ⟨d,hd,hdrop⟩ := drop (inv_pos.mpr hδ)
  have hp := zero_lt_one.trans_le hC
  refine ⟨d+2,C * 9^m,by omega,by positivity,?_⟩
  intro ν hν r l a b S W B hr hrl hab ha hb hw hB hg hf
  have common (X Y : List Site) (hs : ∀ z ∈ X++Y, z ∈ S) (ht : (X++Y).Pairwise (Far l)) :
      ∃ D : NearLeg.Label.Domain, NearLeg.Label.Level ν D (fee ν r b W) (9*B) m 2 C ∧
      Layout D X Y [a,b] [] ∧ Layout D X Y [a] [b] := by
    have hl' : 0 < l := lt_of_lt_of_le (by positivity) hrl
    have hn : (X++Y).Nodup := ht.imp (fun h => far_ne hl' h)
    let T : Set Site := {z | z ∈ X++Y}
    have hT : T ⊆ ↑S := fun _ hx => hs _ hx
    have h : Location T a b (d*r) r := by
      refine ⟨hr,Nat.le_mul_of_pos_left _ hd,hab,?_,fun x hx _ hz _ => hz.boundary (ha x (hT hx)),
        fun x hx => hb x (hT hx)⟩
      intro x hx y hy hne
      have : Std.Symm (Far l) := ⟨fun _ _ => Far.symm⟩
      have hu : Far l x y := ht.set_pairwise hx hy hne
      exact hu.mono (by rwa [← Nat.add_mul])
    have hδ' : Threshold.axial ν (d*r) ≤ δ * Threshold.axial ν r :=
      (inv_mul_le_iff₀ hδ).mp (hdrop hν r hr)
    have hsub : localSites T a r ⊆ localSites ↑S a r := by
      rintro z (hz|⟨u,hu,he⟩)
      · exact .inl hz
      · exact .inr ⟨u,hT hu,he⟩
    have e := Return.Label.estimate h hν hB hw (fun z hz => hg z (hsub hz))
      (fun x hx => hf x (hT hx)) h₁ hδ' (hl hν)
    exact ⟨h.domain,hc hν e le_rfl,
      NearLeg.Label.initial h (fun x hx => ha x (hT hx)) (fun _ hz => hz) hn,
      split_layout h (fun x hx => ha x (hT hx)) (fun _ hz => hz) hn⟩
  have hp' := Return.Label.rate_pos hν r
  constructor
  · intro X Y hm he hs ht
    obtain ⟨D,hD,hu,_⟩ := common X Y hs ht
    have hv := hD X Y [a,b] [] hm.le le_rfl hu
      (by simp only [List.length_cons,List.length_nil]; omega)
    simp only [NearLeg.Label.Bound,NearLeg.Label.value,Dipole.Label.atSites,
      Dipole.Label.doubles,labels_cons,labels_nil,div_one,mul_one,NearLeg.Label.cost,
      hm,NearLeg.Label.price_cons,NearLeg.Label.price_nil] at hv
    rw [fee,fee,ite_eq_right hab,ite_eq_left rfl,mul_pow] at hv
    exact hv.trans_eq (by field_simp)
  · intro X Y hm he hs ht
    obtain ⟨D,hD,_,hu⟩ := common X Y hs ht
    have hv := hD X Y [a] [b] hm.le le_rfl hu
      (by simp only [List.length_cons,List.length_nil,he])
    simp only [NearLeg.Label.Bound,NearLeg.Label.value,Dipole.Label.atSites,
      Dipole.Label.doubles,labels_cons,labels_nil,mul_one,NearLeg.Label.cost,
      hm,NearLeg.Label.price_cons,NearLeg.Label.price_nil] at hv
    rw [mul_div_assoc,fee,fee,ite_eq_right hab,ite_eq_left rfl,mul_pow] at hv
    exact hv.trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window
end
